import Mathlib

open scoped ComplexOrder

/-- Complete positivity of a linear map `T : M_κ → M_μ`: every ampliation
`id_n ⊗ T` (applied blockwise to `M_n(M_κ) = M_{n × κ}`) maps positive
semidefinite matrices to positive semidefinite matrices. -/
def IsCP {κ μ : Type} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    (T : Matrix κ κ ℂ →ₗ[ℂ] Matrix μ μ ℂ) : Prop :=
  ∀ (n : ℕ) (X : Matrix (Fin n × κ) (Fin n × κ) ℂ), X.PosSemidef →
    (Matrix.of fun (p q : Fin n × μ) =>
      T (Matrix.of fun (a b : κ) => X (p.1, a) (q.1, b)) p.2 q.2).PosSemidef

/-- Lemma 2: a unital CP map on `M_n` fixing the rank-one projections
`|v_α⟩⟨v_α|` of a spanning family of unit vectors whose overlap graph
(edge iff `⟨v_α, v_β⟩ ≠ 0`) is connected is the identity. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (ι : Type) (v : ι → Fin n → ℂ),
    IsCP T →
    T 1 = 1 →
    (∀ α, dotProduct (star (v α)) (v α) = 1) →
    (∀ α, T (Matrix.vecMulVec (v α) (star (v α))) = Matrix.vecMulVec (v α) (star (v α))) →
    Submodule.span ℂ (Set.range v) = ⊤ →
    (SimpleGraph.fromRel fun α β => dotProduct (star (v α)) (v β) ≠ 0).Connected →
    T = LinearMap.id
