import P.M29731
import P.M04601
import P.M72776
import P.M05561

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w570399
open Matrix w380013 w380013.w559729
open w692049 (w555103)
open Lie (v298013)
open w476069 (G w681938 w753623)
variable {n l p c : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A B : Type} [CommRing A] [CommRing B] {g g' : w427199 n A}

theorem w858303 (hp : p.Prime) (h : c < p) (j : (p : A) ∈ (⊥ : Ideal A).jacobson) : IsUnit (c.factorial : A) := by
  obtain ⟨u, v, e⟩ : IsCoprime (p : A) c.factorial :=
    Nat.Coprime.cast (hp.coprime_iff_not_dvd.2 fun d => (hp.dvd_factorial.1 d).not_gt h)
  have := Ideal.mem_jacobson_bot.1 j (-u)
  rw [show (p : A) * -u + 1 = v * c.factorial by linear_combination -e] at this
  exact isUnit_of_mul_isUnit_right this
theorem w414567 {c' : ℕ} (h : c' ≤ c) (u : IsUnit (c.factorial : A)) : IsUnit (c'.factorial : A) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial h)) u
theorem w569781 (u : IsUnit (c.factorial : A)) (f : A →+* B) : IsUnit (c.factorial : B) := map_natCast f _ ▸ u.map f
theorem v014755 (u : IsUnit (c.factorial : A)) : w476069.v364617 c (⊤ : Subring A) := let ⟨b, e⟩ := u.exists_left_inv; ⟨b, trivial, e⟩
theorem v511422 (P : w590302 p A) : (p : A) ∈ (⊥ : Ideal A).jacobson :=
  haveI := P.2; IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self _)
theorem w743603 : w231902 H ⊤ g ↔ v298013 H.L g := ⟨fun h => h.1, fun h => ⟨h, fun _ _ _ => trivial⟩⟩
theorem w468587 (a : v298013 H.L g) (f : A →+* B) : v298013 H.L (g.map f) := (w179757 (w743603.2 a) f).1
theorem w601614 {S} : g ∈ w681938 H A S ↔ w467740 H S g := forall₂_congr fun _ _ => not_imp_comm
theorem w844146 {v} : v ∈ w476069.w095070 ⊤ μ ↔ v ⬝ᵥ μ = 0 := ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
theorem w790433 (γ : w476069.w161820 H A) (h : g ∈ G H Λ ⊤) : g⁻¹ ∈ G H Λ ⊤ :=
  let ⟨_, a, e, _⟩ := γ.w086024 h; inv_eq_right_inv e ▸ a
theorem w157545 (γ : w476069.w161820 H A) (h : g ∈ G H Λ ⊤) : w231902 H Λ g := ⟨γ.w667625 h, w601614.1 (γ.w484050 h).2⟩

structure w313887 (H : w555103 n l) (c : ℕ) : Prop where
  w858857 : ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → w753623 H R ∧ w476069.v011509.w112899 H R
  loc : ∀ (R : Type) [CommRing R] [IsLocalRing R], IsUnit (c.factorial : R) → ∀ g : w427199 n R, v298013 H.L g →
    ∀ (F : Type) [Field F] (f : R →+* F), g.map f ∈ G H ⊤ (⊤ : Subring F) → g ∈ G H ⊤ (⊤ : Subring R)
theorem w794211 (h : w476069.w781405) (σ : w476069.Std H) : ∃ c, 0 < c ∧ w313887 H c := by
  obtain ⟨c, c0, hc⟩ := h n l H σ
  obtain ⟨𝒟, -, hD⟩ := hc ⊤
  obtain ⟨c', -, w858857⟩ := σ.w858857
  refine ⟨c + c', by omega, w858857 _ (by omega), fun R _ _ u g a F _ f hf => ?_⟩
  have γ := (w858857 _ (by omega) R u).1
  have v : IsUnit (c.factorial : R) := w414567 (by omega) u
  obtain ⟨δ, ⟨d, k, hk, e⟩, -⟩ := (hD R (v014755 v) g).1 a
  obtain ⟨δ₁, ⟨d₁, k₁, hk₁, e₁⟩, -⟩ := (hD R (v014755 v) 1).1 (w835229 (Λ := ⊤)).1
  rw [w476069.w749008 γ.two] at hk hk₁
  have t : ∀ {δ : w427199 n ℤ} {g k : w427199 n R}, (c.factorial : R) • g = δ.map Int.cast * k →
      (c.factorial : F) • g.map f = δ.map Int.cast * k.map f := fun e => Matrix.ext fun i j => by
    simpa [mul_apply] using congrArg f (congrFun₂ e i j)
  obtain rfl : δ = δ₁ := ((hD F (v014755 (w569781 v f)) _).1 (w468587 a f)).unique
    ⟨d, _, w476069.w749008 (γ.map f).two ▸ w476069.w558780 f γ.two hk, t e⟩
    ⟨d₁, _, w476069.w749008 (γ.map f).two ▸ mul_mem (w476069.w558780 f γ.two hk₁) hf, by
      rw [RingHom.mapMatrix_apply, ← Matrix.mul_assoc, ← t e₁, Matrix.map_one _ (map_zero f) (map_one f), smul_mul_assoc, one_mul]⟩
  obtain ⟨k', hk', e', -⟩ := γ.tow161820.w086024 hk₁
  have : g = k' * k := w766342 v.isRegular (by
    rw [e, ← one_mul (k' * k), ← smul_mul_assoc, e₁, mul_assoc, ← mul_assoc k₁, e', one_mul])
  exact this ▸ mul_mem hk' hk
theorem w313887.mono (κ : w313887 H c) {c' : ℕ} (h : c ≤ c') : w313887 H c' :=
  ⟨fun R _ u => κ.w858857 R (w414567 h u), fun R _ _ u => κ.loc R (w414567 h u)⟩
theorem w499190 [IsLocalRing A] (γ : w753623 H A) (δ : w476069.v011509.w112899 H A) (h : g ∈ G H ⊤ ⊤) (a : w231902 H (w476069.w095070 ⊤ μ) g) :
    g ∈ G H (w476069.w095070 ⊤ μ) ⊤ := by
  have s := w601614.2 a.2
  obtain ⟨u, hu, u', hu', m, hm, e⟩ := γ.w497964 δ h (w476069.w952275 (ν := μ) (mul_nonsing_inv _ (w433939 a))
    (.inr (w476069.w679883 (w476069.w005267 s fun v z => (w844146.1 z).ge)).2))
  obtain ⟨v, w573381, -, e'⟩ := γ.tow161820.w340419 hu
  have w942729 := (γ.tow161820.w484050 hm).2
  have : g - m = m * (u' - 1) - (v - 1) * g := by
    rw [sub_mul, e, ← mul_assoc, ← mul_assoc, e']; noncomm_ring
  rw [sub_eq_zero.1 (w476069.w842307 (S' := {w | w ⬝ᵥ μ ≠ 0}) (sub_mem s w942729) (this ▸ sub_mem
    (w476069.w680974 w942729 (γ.tow161820.w171840.1 hu').2 fun x a y b => ?_) (w476069.w680974 (γ.tow161820.w171840.1 w573381).2 s fun x a y b => ?_))
    fun v a b => b (w844146.1 a))]
  · exact hm
  · have := w844146.1 a; have := b.2; simp only [Set.mem_setOf_eq, add_dotProduct]; omega
  · have := w844146.1 b; have := a.2; rw [dotProduct_neg] at this; simp only [Set.mem_setOf_eq, add_dotProduct]; omega
theorem w313887.v202846 [IsDomain A] (κ : w313887 H c) (u : IsUnit (c.factorial : A)) (a : v298013 H.L g) {F : Type} [Field F] (f : A →+* F) :
    g.map f ∈ G H ⊤ ⊤ ↔ g.map (algebraMap A (FractionRing A)) ∈ G H ⊤ ⊤ := by
  haveI := RingHom.ker_isPrime f
  let R := Localization.AtPrime (RingHom.ker f)
  have v := w569781 u (algebraMap A R)
  have t : ∀ (K : Type) [Field K] (s : A →+* K), (∀ y : (RingHom.ker f).primeCompl, IsUnit (s y)) →
      (g.map s ∈ G H ⊤ ⊤ ↔ g.map (algebraMap A R) ∈ G H ⊤ ⊤) := fun K _ s hs => by
    have e : (g.map (algebraMap A R)).map (IsLocalization.lift hs) = g.map s := Matrix.ext fun i j => IsLocalization.lift_eq hs _
    exact e ▸ ⟨κ.loc R v _ (w468587 a _) K _, w476069.w558780 _ (κ.w858857 R v).1.two⟩
  exact (t F f fun y => Ne.isUnit y.2).trans (t _ _ fun y => Ne.isUnit fun z => y.2 (by
    rw [(injective_iff_map_eq_zero _).1 (IsFractionRing.injective A _) _ z]; exact zero_mem _)).symm
theorem w313887.w844389 (κ : w313887 H c) (u : IsUnit (c.factorial : A)) (a : v298013 H.L g) {Q : Ideal A} (q : Q.IsPrime) {F F' : Type} [Field F]
    [Field F'] {f : A →+* F} {f' : A →+* F'} (e : ∀ x ∈ Q, f x = 0) (e' : ∀ x ∈ Q, f' x = 0) (h : g.map f ∈ G H ⊤ ⊤) :
    g.map f' ∈ G H ⊤ ⊤ :=
  (κ.v202846 (w569781 u (Ideal.Quotient.mk Q)) (w468587 a (Ideal.Quotient.mk Q)) (Ideal.Quotient.lift Q f' e')).2
    ((κ.v202846 (w569781 u (Ideal.Quotient.mk Q)) (w468587 a (Ideal.Quotient.mk Q)) (Ideal.Quotient.lift Q f e)).1 h)

theorem v133105 (h : w476069.w781405) : w976962 := fun _ _ _ σ => let ⟨c, c0, κ⟩ := w794211 h σ
  ⟨c, c0, fun _ _ _ hp hc _ _ _ _ _ j a _ _ f hf =>
    ⟨a, fun _ _ f' => (κ.v202846 (w858303 hp hc j) a f').2 ((κ.v202846 (w858303 hp hc j) a f).1 hf)⟩⟩

end w581521.w556393.w570399
