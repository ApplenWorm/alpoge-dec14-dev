module
public import P.M26065
public import P.M13136
import P.M94378
import P.M37323
import P.M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w127841
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter w920300.v359527

theorem w198112 {P a k : ℕ} (hP : P.Prime) (hk : k ≤ a) (ha : a < P) (n : ℕ) :
    Nat.Coprime (a.choose k) (P ^ n) := by
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, hP.coprime_iff_not_dvd]
  intro h
  have hfac : a.choose k ∣ a.factorial :=
    Dvd.intro (k.factorial * (a - k).factorial) (by rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk])
  have := (hP.dvd_factorial).1 (h.trans hfac)
  omega

def w576240 (m k : ℕ) : Fin (m + 1) ≃ {a : Fin (m + k + 1) // k ≤ (a : ℕ)} where
  toFun l := ⟨⟨(l : ℕ) + k, by have := l.isLt; omega⟩, by simp⟩
  invFun a := ⟨(a.1 : ℕ) - k, by have := a.1.isLt; omega⟩
  left_inv l := by ext; simp
  right_inv a := by
    apply Subtype.ext
    apply Fin.ext
    have := a.2
    simp only
    omega

theorem w906670 {P : Nat.Primes} {n m k : ℕ} (hP : m + k < (P : ℕ))
    {E : w131897 → Unit × Fin (m + k + 1) → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) : w369767 (w751062 k m E) := by
  have h1 := w664613.w505723 hE
  have h2 := w263571 (e := fun (a : Fin (m + k + 1)) ω => E ω ((), a)) h1 fun a => k ≤ (a : ℕ)
  have h3 := w063112.w812984 h2
  let u : Fin (m + 1) → (ZMod ((P : ℕ) ^ n))ˣ := fun l =>
    ZMod.unitOfCoprime (((l : ℕ) + k).choose k)
      (w198112 P.2 (by omega) (by have := l.isLt; omega) n)
  let e : ({a : Fin (m + k + 1) // k ≤ (a : ℕ)} → ZMod ((P : ℕ) ^ n)) ≃
      (Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) :=
    ((w576240 m k).symm.arrowCongr (Equiv.refl _)).trans
      ((Equiv.piCongrRight fun l : Fin (m + 1) => Units.mulLeft (u l)).trans
        ((Equiv.uniqueProd (Fin (m + 1)) Unit).symm.arrowCongr (Equiv.refl _)))
  have h4 := w357961.w075803.w110713.w523873 h3 e
  convert h4 using 1
  funext o α
  obtain ⟨⟨⟩, l⟩ := α
  have hl : (l : ℕ) + k ≤ m + k := by have := l.isLt; omega
  simp [w751062, v795985.v121055, hl, e, u, w576240, Equiv.uniqueProd]

theorem w175788 {w : w883580.w178017} (n : ℕ) (ϖ : ℝ≥0) {r m k : ℕ} (w062960 : m + k = r) (g : w566519) {f : ℕ → ℕ}
    (w044520 : ∀ i, f i ≤ n) (P : Nat.Primes) (hP : r < (P : ℕ)) :
    Eqv (fun E : w131897 → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n) => w967363 (w := w) n ϖ m k g f P (w751062 k m E)) := by
  subst w062960
  intro γ E hE
  exact w664613.w456076 (w := w) n ϖ m k g w044520 P γ (w751062 k m E) (w906670 hP hE)

end w920300.v359527.w127841
