/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

/-!
# Sparse elimination

Elimination graphs and the fill-path characterization of their edges.
-/

public section

noncomputable section

namespace NASC

/-- An elimination graph on the same vertices after making a vertex's neighbors a clique
and isolating that vertex. -/
def eliminateVertex {V : Type*} (G : SimpleGraph V) (v : V) : SimpleGraph V where
  Adj i j := i ≠ j ∧ i ≠ v ∧ j ≠ v ∧ (G.Adj i j ∨ G.Adj i v ∧ G.Adj v j)
  symm := by
    constructor; intro i j h; obtain ⟨hij, hiv, hjv, h⟩ := h
    exact ⟨hij.symm, hjv, hiv, h.elim (fun h ↦ Or.inl h.symm)
      (fun h ↦ Or.inr ⟨h.2.symm, h.1.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- After eliminating `v`, two distinct vertices other than `v` are adjacent when they were
adjacent or both were adjacent to `v`. -/
theorem eliminateVertex_adj {V : Type*} {G : SimpleGraph V} {v i j : V} :
    (eliminateVertex G v).Adj i j ↔
      i ≠ j ∧ i ≠ v ∧ j ≠ v ∧ (G.Adj i j ∨ G.Adj i v ∧ G.Adj v j) := Iff.rfl

/-- Eliminate the vertices in an ordered list from a graph. -/
def eliminateVertices {V : Type*} (G : SimpleGraph V) (vs : List V) : SimpleGraph V :=
  vs.foldl eliminateVertex G

/-- Eliminating no vertex leaves the graph unchanged. -/
@[simp]
theorem eliminateVertices_nil {V : Type*} (G : SimpleGraph V) : eliminateVertices G [] = G :=
  (rfl)

/-- Eliminating `v :: vs` eliminates `v` first and then the vertices of `vs` in order. -/
@[simp]
theorem eliminateVertices_cons {V : Type*} (G : SimpleGraph V) (v : V) (vs : List V) :
    eliminateVertices G (v :: vs) = eliminateVertices (eliminateVertex G v) vs := (rfl)

/-- Expanding the edges of an elimination-graph walk inserts only the eliminated vertex. -/
private theorem exists_walk_of_eliminateVertex_walk {V : Type*} {G : SimpleGraph V} {v i j : V}
    (w : (eliminateVertex G v).Walk i j) :
    ∃ u : G.Walk i j, ∀ a ∈ u.support, a = v ∨ a ∈ w.support := by
  induction w with
  | nil => exact ⟨.nil, fun _ h ↦ Or.inr h⟩
  | @cons i k j h w ih =>
    obtain ⟨u, hu⟩ := ih; rcases (eliminateVertex_adj.mp h).2.2.2 with hG | ⟨hiv, hvk⟩
    · refine ⟨u.cons hG, fun a ha ↦ ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inr (List.mem_cons_self ..)
      · exact (hu a ha).imp_right (List.mem_cons_of_mem _)
    · refine ⟨(u.cons hvk).cons hiv, fun a ha ↦ ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inr (List.mem_cons_self ..)
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inl rfl
      · exact (hu a ha).imp_right (List.mem_cons_of_mem _)

/-- A walk whose endpoints survive elimination can be shortened to avoid the eliminated vertex. -/
private theorem exists_eliminateVertex_walk_of_walk {V : Type*} {G : SimpleGraph V}
    {v i j : V} (w : G.Walk i j) (hi : i ≠ v) (hj : j ≠ v) :
    ∃ u : (eliminateVertex G v).Walk i j, u.support ⊆ w.support := by
  classical
  suffices h : ∀ N : ℕ, ∀ {a b : V} (p : G.Walk a b), a ≠ v → b ≠ v →
      p.length ≤ N → ∃ u : (eliminateVertex G v).Walk a b, u.support ⊆ p.support by
    exact h w.length w hi hj le_rfl
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro i j w hi hj hlen; cases w with
    | nil => exact ⟨.nil, List.Subset.refl _⟩
    | @cons i k j hik w =>
      by_cases hk : k = v
      · subst k
        cases w with
        | nil => exact (hj rfl).elim
        | @cons k l j hkl w =>
          have hshort : w.length < N := by
            simp only [SimpleGraph.Walk.length_cons] at hlen; omega
          obtain ⟨u, hu⟩ := ih w.length hshort w hkl.ne.symm hj le_rfl; by_cases hil : i = l
          · subst l
            exact ⟨u, fun _ ha ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hu ha))⟩
          · have he : (eliminateVertex G v).Adj i l :=
              eliminateVertex_adj.mpr ⟨hil, hi, hkl.ne.symm, Or.inr ⟨hik, hkl⟩⟩
            refine ⟨u.cons he, fun a ha ↦ ?_⟩; rcases List.mem_cons.mp ha with rfl | ha
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hu ha))
      · have hshort : w.length < N := by
          simp only [SimpleGraph.Walk.length_cons] at hlen; omega
        obtain ⟨u, hu⟩ := ih w.length hshort w hk hj le_rfl
        have he : (eliminateVertex G v).Adj i k :=
          eliminateVertex_adj.mpr ⟨hik.ne, hi, hk, Or.inl hik⟩
        refine ⟨u.cons he, fun a ha ↦ ?_⟩; rcases List.mem_cons.mp ha with rfl | ha
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hu ha)

/-- An eliminated vertex cannot occur along a walk starting at a surviving vertex. -/
private theorem ne_of_mem_eliminateVertex_walk {V : Type*} {G : SimpleGraph V}
    {v i j a : V} (w : (eliminateVertex G v).Walk i j) (hi : i ≠ v)
    (ha : a ∈ w.support) : a ≠ v := by
  induction w with
  | nil => exact fun h ↦ hi ((List.mem_singleton.mp ha).symm.trans h)
  | @cons s k t h w ih =>
    rcases List.mem_cons.mp ha with rfl | hm
    · exact hi
    · exact ih (eliminateVertex_adj.mp h).2.2.1 hm

/-- **Gap 3.15.** The fill-path characterization after eliminating a list of vertices.
The walk formulation allows loop removal without changing the surviving endpoints. -/
theorem eliminateVertices_adj_iff_exists_walk {V : Type*} (G : SimpleGraph V)
    (vs : List V) {i j : V} (hij : i ≠ j) (hi : i ∉ vs) (hj : j ∉ vs) :
    (eliminateVertices G vs).Adj i j ↔
      ∃ w : G.Walk i j, ∀ v ∈ w.support, v = i ∨ v = j ∨ v ∈ vs := by
  induction vs generalizing G with
  | nil =>
    rw [eliminateVertices_nil]; refine ⟨fun h ↦ ⟨h.toWalk, ?_⟩, ?_⟩
    · simp [SimpleGraph.Walk.support]
    · rintro ⟨w, hw⟩
      cases w with
      | nil => exact (hij rfl).elim
      | @cons i k j h w =>
        have hk := hw k (List.mem_cons_of_mem _ w.start_mem_support); rcases hk with he | he | he
        · exact (h.ne he.symm).elim
        · exact he ▸ h
        · exact (List.not_mem_nil he).elim
  | cons v vs ih =>
    have hi' : i ≠ v := fun h ↦ hi (List.mem_cons.mpr (Or.inl h))
    have hj' : j ≠ v := fun h ↦ hj (List.mem_cons.mpr (Or.inl h)); rw [eliminateVertices_cons,
      ih (eliminateVertex G v) (fun h ↦ hi (List.mem_cons_of_mem _ h))
        (fun h ↦ hj (List.mem_cons_of_mem _ h))]
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨u, hu⟩ := exists_walk_of_eliminateVertex_walk w; refine ⟨u, fun a ha ↦ ?_⟩
      rcases hu a ha with h | h
      · exact Or.inr (Or.inr (List.mem_cons.mpr (Or.inl h)))
      · exact (hw a h).imp_right (Or.imp_right (List.mem_cons_of_mem _))
    · rintro ⟨w, hw⟩
      obtain ⟨u, hu⟩ := exists_eliminateVertex_walk_of_walk w hi' hj'; refine ⟨u, fun a ha ↦ ?_⟩
      have hav := ne_of_mem_eliminateVertex_walk u hi' ha
      exact (hw a (hu ha)).imp_right (Or.imp_right fun h ↦ (List.mem_cons.mp h).resolve_left hav)

end NASC
