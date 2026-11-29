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
  theorem, and smooth bump functions. The Legendre–Galerkin solve uses
  the equivalence between a nondegenerate finite-dimensional bilinear form
  and the algebraic dual.
- The stationary iteration proof uses Mathlib's Gelfand formula. The matrix
  function proofs use its polynomial Taylor and Hasse derivative identities
  and the Cauchy formula for higher derivatives. The QR proof uses its
  Gram–Schmidt completion, and the least-squares proofs use its adjoint
  criterion for minimizers.
- The approximation and quadrature proofs use Mathlib's finite-dimensional
  evaluation criterion, nodal polynomials, Rolle's theorem, orthogonal
  projection identity, formal power series truncation, and positivity criterion
  for integrals. The Jacobi determinant recurrence adapts Mathlib's
  tridiagonal Cartan matrix argument.
- The interval and nonlinear equation proofs use Mathlib's mean value,
  intermediate value, and integrated derivative bounds, its Neumann criterion
  for invertibility, and its contraction theorem. The Tikhonov existence proof
  uses its Lax–Milgram equivalence, and the Picard criterion uses summability
  for orthogonal families.
- Fourier aliasing uses Mathlib's pointwise Fourier reconstruction. The
  Gaussian proofs use Fernique integrability, Parseval's identity and the
  Borel–Cantelli theorem. The continuous-kernel and second-kind equation
  proofs use Arzelà–Ascoli and continuity of inversion.
- TauCeti's rectangular singular value decomposition, Cauchy interlacing,
  and Hermite interpolation supply the singular vector, interlacing, and
  polynomial jet results. The thin QR uniqueness proof uses TauCeti's
  positive-diagonal Cholesky factorization and its triangular unitary
  criterion. The Frobenius-norm approximation proof uses its singular-value
  estimates and orthonormal-basis norm sums. POD also uses the range projection
  formula for a partial isometry. The Fredholm alternative for the
  dual pair uses TauCeti's index-zero theorem for a compact perturbation of the
  identity.
- TauCeti's supporting-plane inequality for a differentiable convex function
  gives the lower bound used in the gradient descent proof.
- TauCeti provides the weak Sobolev spaces, bounded boundary trace,
  and weak Dirichlet formulation used by the finite and boundary element
  modules. The Prager–Synge proof uses its gradient-inner-product form of
  the Poisson energy. The stochastic equation module uses TauCeti's Itô integral
  predicate and deterministic Wiener integral. The ReLU approximation
  module uses TauCeti's multilayer perceptron evaluator.
- The reference polynomial finite-element proofs use Mathlib's Euler identity
  and TauCeti's homogeneous component identities and polynomial Poincaré lemma.

The [coverage inventory](STRUCTURE.md#source-baseline) records the pinned
library revisions.
