import Mathlib

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

noncomputable def TraceAnticoherence.dickeIsometry (n : ℕ) :
    Matrix (Fin n → Fin 2) (Fin (n + 1)) ℂ :=
  fun x r => if (∑ k, (x k).val) = r.val then
    (Real.sqrt (n.choose r.val : ℝ) : ℂ)⁻¹ else 0

def TraceAnticoherence.tensorOp {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x y => ∏ i, M i (x i) (y i)

noncomputable def TraceAnticoherence.spinAction (n : ℕ)
    (u : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (TraceAnticoherence.dickeIsometry n)ᴴ *
    TraceAnticoherence.tensorOp (fun _ : Fin n => u.val) *
    TraceAnticoherence.dickeIsometry n

noncomputable def TraceAnticoherence.partialTraceRight {A B : Type*} [Fintype B]
    (joint : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  fun a c => ∑ b, joint (a, b) (c, b)

noncomputable def TraceAnticoherence.reducedState {n : ℕ} (t : ℕ)
    (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ :=
  if ht : t ≤ n then
    let e : (Fin t → Fin 2) × (Fin (n - t) → Fin 2) ≃ (Fin n → Fin 2) :=
      (Fin.appendEquiv t (n - t)).trans
        (Equiv.cast (congrArg (fun m => Fin m → Fin 2) (Nat.add_sub_of_le ht)))
    (TraceAnticoherence.dickeIsometry t)ᴴ *
      TraceAnticoherence.partialTraceRight
        ((TraceAnticoherence.dickeIsometry n * ρ * (TraceAnticoherence.dickeIsometry n)ᴴ).submatrix e e) *
      TraceAnticoherence.dickeIsometry t
  else 0

noncomputable def TraceAnticoherence.traceNorm {m n R : Type*} [Fintype m] [Fintype n]
    [RCLike R] (A : Matrix m n R) : ℝ :=
  open Classical MatrixOrder in
  RCLike.re (CFC.sqrt (Aᴴ * A)).trace

noncomputable def TraceAnticoherence.maximallyMixed (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  (1 / (d : ℝ)) • 1

noncomputable def TraceAnticoherence.normalizer (t : ℕ) : ℝ :=
  sSup {d : ℝ | ∃ σ : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ,
    σ.PosSemidef ∧ σ.trace = 1 ∧ d = TraceAnticoherence.traceNorm
      (σ - TraceAnticoherence.maximallyMixed (t + 1))}

noncomputable def TraceAnticoherence.anticoherence {n : ℕ} (t : ℕ)
    (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : ℝ :=
  1 - TraceAnticoherence.traceNorm (TraceAnticoherence.reducedState t ρ -
    TraceAnticoherence.maximallyMixed (t + 1)) / TraceAnticoherence.normalizer t

/-- Tensor product of linear matrix maps in the matrix-unit bases.
    This construction follows Alex Meiburg's Physlib implementation via TrureTuring. -/
noncomputable def TraceAnticoherence.kron {A B C D R : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [Fintype C] [Fintype D] [DecidableEq C]
    [CommSemiring R]
    (f : Matrix A A R →ₗ[R] Matrix B B R) (g : Matrix C C R →ₗ[R] Matrix D D R) :
    Matrix (A × C) (A × C) R →ₗ[R] Matrix (B × D) (B × D) R :=
  let tensorMatrix := LinearMap.toMatrix
    (Module.Basis.tensorProduct (Matrix.stdBasis R A A) (Matrix.stdBasis R C C))
    (Module.Basis.tensorProduct (Matrix.stdBasis R B B) (Matrix.stdBasis R D D))
    (TensorProduct.map f g)
  let reindexed := Matrix.reindex (Equiv.prodProdProdComm B B D D)
    (Equiv.prodProdProdComm A A C C) tensorMatrix
  Matrix.toLin (Matrix.stdBasis R (A × C) (A × C)) (Matrix.stdBasis R (B × D) (B × D)) reindexed

def TraceAnticoherence.IsCovariantChannel {n : ℕ}
    (φ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ[ℂ] Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Prop :=
  (∀ k : ℕ, ∀ ⦃x : Matrix (Fin (n + 1) × Fin k) (Fin (n + 1) × Fin k) ℂ⦄, x.PosSemidef →
    (TraceAnticoherence.kron φ (LinearMap.id : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ]
      Matrix (Fin k) (Fin k) ℂ) x).PosSemidef) ∧
  (∀ x, (φ x).trace = x.trace) ∧
  ∀ (u : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
    φ (TraceAnticoherence.spinAction n u * x * (TraceAnticoherence.spinAction n u)ᴴ) =
      TraceAnticoherence.spinAction n u * φ x * (TraceAnticoherence.spinAction n u)ᴴ

/-- The trace-norm candidate is nondecreasing under all covariant spin channels. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ t : ℕ, 1 ≤ t → t ≤ n →
    ∀ φ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ[ℂ] Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      TraceAnticoherence.IsCovariantChannel φ →
    ∀ ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      ρ.PosSemidef → ρ.trace = 1 →
        TraceAnticoherence.anticoherence t ρ ≤ TraceAnticoherence.anticoherence t (φ ρ)
