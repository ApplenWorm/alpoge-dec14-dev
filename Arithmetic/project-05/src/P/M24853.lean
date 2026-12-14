module
public import P.M11172
public import P.M82638

@[expose] public section

noncomputable section
namespace w387988.w430892.w515944
open Module MvPolynomial w793169

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ}
  {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def v918387 {n g : ℕ} (s : Fin n → Fin g) (j : Fin n) (a : Fin g) : k := if a = s j then 1 else 0

theorem w023904 {n g : ℕ} (s : Fin n → Fin g) (e : Fin n → Fin g → k)
    (he : ∀ i j, e i (s j) = if i = j then 1 else 0) (j m : Fin n) :
    ∑ a, v918387 s j a * e m a = if j = m then 1 else 0 := by
  simp only [v918387, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, he m j]
  exact if_congr eq_comm rfl rfl

def w432388 (Φ : ω.w126505 o ξ) (y : Fin Φ.n → K) : K :=
  (Matrix.of fun m t => Φ.D t (y m) / y m).det

def w111519 (Φ : ω.w126505 o ξ) (lam : Fin Φ.n → Fin ω.g → k) (q : K)
    (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1)) : Prop :=
  ∀ b β, ξ b ≠ 0 → (∀ l ∈ ω.Λ b, β l = false) →
    q = ∑ τ : Fin Φ.n → Fin (r + 2), (∏ m, w098999 ω lam ξ b β (J m) (τ m)) *
      w432388 Φ (fun m => w223371 ξ b β (u₀ b β) (τ m))

theorem w560938 [CharZero k] (hρ : v178736 ρ) (Φ : ω.w126505 o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    (w605702 : ∀ j m, ∑ a, lam j a * Φ.e m a = if j = m then 1 else 0)
    (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) : w111519 Φ lam 1 u₀ Fin.succ :=
  fun b β hb hβ => w528121 hρ Φ lam w605702 hb β hβ (u₀ b β)

theorem w638483 [CharZero k] (hρ : v178736 ρ) (Φ : ω.w126505 o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    (w605702 : ∀ j m, ∑ a, lam j a * Φ.e m a = if j = m then 1 else 0) (u : K) (i : Fin Φ.n) :
    w111519 Φ lam (Φ.D i u / u) (fun _ _ => u) fun m => if m = i then 0 else m.succ :=
  fun b β hb hβ => w423596 hρ Φ lam w605702 hb β hβ u i

end w387988.w430892.w515944
