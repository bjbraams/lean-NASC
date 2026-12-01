# Credits

The statements follow the [mathematical synopsis](SYNOPSIS.md) and
[gap catalogue](GAPS.md). The synopsis reference guide and the
[bibliography](NASC-bib.md) give the mathematical source provenance.

- Mathlib provides the finite-dimensional singular-value and matrix APIs,
  the cyclic Fourier transform with its standard additive character,
  Lagrange interpolation, Vandermonde nonsingularity for Prony reconstruction,
  and multivariate Gaussian and covariance operators. The Gaussian covariance
  statements use the uncentered
  operator applied to the centered law.
- The conditioning proofs use Mathlib's derivative norm bound for locally
  Lipschitz maps and its Hahn–Banach norming functional. The compact-operator
  proof uses the finite-dimensionality criterion from a totally bounded
  neighborhood.
- The variational and finite-difference proofs use Mathlib's quotient norms,
  Hahn–Banach theorem, fundamental theorem of calculus, Banach–Steinhaus
  theorem, and smooth bump functions. The periodic stability criterion also
  uses the cyclic Fourier equivalence, and the heat stability bound uses the
  Hermitian spectral theorem. The Legendre–Galerkin solve uses
  the equivalence between a nondegenerate finite-dimensional bilinear form
  and the algebraic dual.
- The stationary iteration proof uses Mathlib's Gelfand formula. The matrix
  function proofs use its polynomial Taylor and Hasse derivative identities
  and the Cauchy formula for higher derivatives. The Sylvester spectrum uses
  invariant subspaces and the existence of eigenvalues over an algebraically
  closed field. The QR and Arnoldi proofs use Gram–Schmidt completion, and the
  least-squares proofs use the adjoint criterion for minimizers. The
  Chebyshev semi-iteration proof uses Mathlib's Chebyshev extremal theorem.
- The approximation and quadrature proofs use Mathlib's finite-dimensional
  evaluation criterion, nodal polynomials, Rolle's theorem, orthogonal
  projection identity, formal power series truncation, and positivity criterion
  for integrals. The Jacobi determinant recurrence adapts Mathlib's
  tridiagonal Cartan matrix argument. The Chebyshev barycentric formula uses
  the Lagrange nodal weights and the Chebyshev identities for the Lobatto nodes.
  The Euler–Maclaurin quadrature proof uses TauCeti's integer-endpoint expansion
  and Mathlib's Bernoulli Fourier series and weighted integral mean-value theorem.
  The analytic trapezoidal estimate combines Mathlib's analytic identity theorem
  with TauCeti's strip Fourier bounds and exponential lattice sum.
- The interval and nonlinear equation proofs use Mathlib's mean value,
  intermediate value, and integrated derivative bounds, its Neumann criterion
  for invertibility, and its contraction theorem. The Tikhonov existence proof
  uses its Lax–Milgram equivalence, and the Picard criterion uses summability
  for orthogonal families. The interval box certificates use TauCeti's
  Brouwer fixed-point theorem and continuity of parameter-dependent interval
  integrals. Mathlib supplies the segment fundamental theorem of calculus,
  compact convex Lipschitz estimates, and the operator norm given by absolute
  row sums.
- Fourier aliasing uses Mathlib's pointwise Fourier reconstruction. The
  Gaussian proofs use Fernique integrability, Parseval's identity and the
  Borel–Cantelli theorem. The continuous-kernel and second-kind equation
  proofs use Arzelà–Ascoli and continuity of inversion. Stochastic Galerkin
  approximation uses Mathlib's Bochner $L^2$ operations and Lax–Milgram
  equivalence. The studentized Monte Carlo estimate uses its strong law,
  central limit theorem, and portmanteau theorem.
- TauCeti's rectangular singular value decomposition, Cauchy interlacing,
  and Hermite interpolation supply the singular vector, interlacing, and
  polynomial jet results. The thin QR uniqueness proof uses TauCeti's
  positive-diagonal Cholesky factorization and its triangular unitary
  criterion. The shifted QR step uses the diagonal entries of the inverse of
  a triangular matrix from the same library. The Frobenius-norm approximation
  proof uses its singular-value estimates and orthonormal-basis norm sums. POD also uses the range projection
  formula for a partial isometry. The Fredholm alternative for the
  dual pair uses TauCeti's index-zero theorem for a compact perturbation of the
  identity.
- The sharp linear-system perturbation limit uses the norming direction and backward error
  from Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed., Theorems 7.1–7.2
  (pp. 132–133). Mathlib supplies compactness of the unit sphere and the operator-norm
  supremum formula.
- The Newton–Kantorovich proof follows Ciarlet, *Linear and Nonlinear Functional Analysis
  with Applications*, Theorem 7.7-3 (pp. 485–492). Mathlib supplies the Cauchy limit and
  the bound by the integral of a derivative norm. The critical case uses continuity on
  the closed ball together with derivative estimates along open segments.
- The primal–dual gap proof follows Chambolle and Pock, *An Introduction to Continuous
  Optimization for Imaging*, Theorem 5.1 (pp. 213–214) and §C.1 (pp. 297–298).
  Mathlib supplies finite Jensen's inequality for the average of the iterates.
- TauCeti's supporting-plane inequality for a differentiable convex function
  gives the lower bound used in the gradient descent proof.
- TauCeti provides the weak Sobolev spaces, bounded boundary trace,
  and weak Dirichlet formulation used by the finite and boundary element
  modules. The Prager–Synge proof uses its gradient-inner-product form of
  the Poisson energy. The stochastic equation module uses TauCeti's Itô integral
  predicate and deterministic Wiener integral. The ReLU approximation
  module uses TauCeti's multilayer perceptron evaluator.
- Mathlib supplies the closed graph theorem and orthogonal projections for the
  generalized inverse, the Fitting decomposition for the Weierstrass pencil,
  the Picard fixed point for convergence of Euler polygons, and the adjoint
  identities for the multilevel estimates.
- The reference polynomial finite-element proofs use Mathlib's Euler identity
  and TauCeti's homogeneous component identities and polynomial Poincaré lemma.

- The floating-point relative error proof uses Mathlib's integer logarithm and
  floor inequalities to locate adjacent representable numbers. The
  Hoffman–Wielandt proof combines its Birkhoff theorem with TauCeti's unitary
  diagonalization of normal matrices.
- The M-matrix proofs use TauCeti's Perron–Frobenius and Collatz–Wielandt results
  together with Mathlib's Gelfand formula. The SOR proofs use the matrix
  spectrum and eigenvector correspondence from TauCeti and Mathlib's positive
  cone and block triangular determinant. The Jacobi identity also uses Mathlib's
  positive square root and the equality of the spectral radius and norm for a
  self-adjoint matrix. The Sylvester and Lyapunov integral
  formulas combine TauCeti's exponential decay estimate with Mathlib's
  improper fundamental theorem of calculus and positivity of integrals.
- The Bernstein ellipse proof uses TauCeti's strip coefficient estimates.
  The sampling proof uses Mathlib's Fourier inversion and interval Parseval theorem.
  The Golub–Welsch proof uses Mathlib's polynomial degree filtration and
  division by a monic polynomial. The Gauss error proof uses TauCeti's Hermite
  interpolation and Mathlib's Rolle theorem. The Peano kernel representation
  uses Mathlib's integral Taylor remainder and Fubini's theorem. The spline
  curvature identity uses Mathlib's interval integration by parts.
- The secant and multistep proofs use Mathlib's mean-value theorem, Taylor
  estimates and polynomial factorization over the complex numbers.
  The Strang splitting proof uses its analytic Taylor remainder and divisibility
  criterion for powers of the polynomial variable. The conservation-law proofs
  use its improper fundamental theorem of calculus, translation invariance,
  Fubini's theorem and smooth bump functions.
- The mixed Galerkin proofs use TauCeti's closed-range and duality results
  and Mathlib's first-order optimality for a quadratic minimum. The compact
  perturbation proof uses Mathlib's Ascoli theorem and Fredholm alternative.
  The affine interpolation estimate uses Mathlib's Lagrange unisolvence and
  iterated derivative chain rule. The two-level convergence identity uses
  its Rayleigh extremum theorem and coercive operator invertibility.
- The Hellinger stability proof uses Mathlib's Bochner integral comparison
  and estimates for the exponential and inverse square root. The tractability
  equivalence uses its summability of inverse powers and estimates for sums
  of nonnegative series.

The [coverage inventory](STRUCTURE.md#source-baseline) records the pinned
library revisions.
