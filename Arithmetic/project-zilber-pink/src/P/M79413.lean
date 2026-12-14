import P.M20723
import P.M86607
import P.M37438
import P.M05700
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w559729
open Matrix
open w692049 (w555103)
variable {n l p m N : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {a : w151962 n m R} {I : Ideal A} {π : A} {x x₁ x₂ : R →+* A} {g Γ Y₁ Y₂ : w427199 n A}
theorem w246680 {w534445 w540083 : ℕ} {w531310 w318115 : w399838.Y.w632472} {P Q : w459411} (a : w921096 (w185926 := w534445) (Sₜ := w531310) fun e _ => P e) (b : w921096 (w185926 := w540083) (Sₜ := w318115) fun e _ => P e → Q e) : w921096 (w185926 := (Nat.mul 30 (Nat.add (Nat.add (w399838.Y.v836415 1) w534445) w540083))) (Sₜ := (w531310).v873474 (w318115)) fun e _ => Q e := fun s =>
  let (.intro (b := _) c ⟨h, u⟩) := a s
  let (.intro (b := _) c' ⟨_, v⟩) := b s
  ⟨c + c', by omega, fun p e t l => v p e t (by omega) (u p e t (by omega))⟩
theorem w016110 {w534445 : ℕ} {w531310 : w399838.Y.w632472} {Q : ∀ (_ : ℕ) {n l : ℕ}, w555103 n l → (Fin l → ℤ) → w476069.v574918 l → Prop} (h : w453426 (w185926 := w534445) (Sₜ := w531310) fun p _ _ H μ Λ _ => Q p H μ Λ) {P : w459411}
    (k : ∀ p (e : Loc p), (∀ Λ, Q p e.H e.μ Λ) → P e) : w921096 (w185926 := (Nat.mul 30 (Nat.add (w399838.Y.v836415 1) w534445))) (Sₜ := w531310) fun e _ => P e := fun s =>
  (h _ _ s.H s.hH.1).v817128 fun c u => ⟨u.1, fun p e t l => k p e fun Λ => by
    subst t
    exact u.2 Λ p _ e.v.hp.1 l fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; rw [abs_le]; omega⟩
namespace w403676
variable (W : w403676 p H μ Λ) (o : a.v364617 p H μ Λ) (d : w544874 p I π) (u : IsRegular Γ.det)
include W o d u
end w403676
theorem w735984 (ty : w372996) (fb : w010274) (w656176 : w186554) (w603763 : w300258) (w520074 : w059330) (w952944 : w805504) (ext : w701680) : w772874 := w581521.w380013.w735131.up (
  w246680 w520074 (w246680 w952944 (w246680 ext (w016110 (w745321 ty fb w656176) fun p e W ext w952944 w520074 r m R _ a x G₂ G g o w942729 w530770 al w741901 w109143 wn b c => by
  replace W := W ⊤
  obtain ⟨ty, fb, -⟩ := W.ch _ _ a o
  obtain ⟨-, l', P, -⟩ := w603763 p 1 _ _ W.hp.1 r.w857491.1.1 r.w857491.1.2.1
  replace l' := l' _ r.w857491.1
  obtain ⟨w382319, w174256, w382937, st⟩ := r.w318654
  have := w678882.v202846 r
  have inj : Function.Injective r.ι := (injective_iff_map_eq_zero _).2 fun s h => w678882.w598952 P.2 (α := {s // r.ι s = 0}) (·.1)
    (fun s => let ⟨s', e⟩ := st s.1 (by rw [s.2]; exact dvd_zero _); ⟨1, ⟨s', w382319.1.left.mul_left_eq_zero_iff.1 (by
      rw [← map_natCast r.ι, ← map_mul, ← e, s.2])⟩, by rw [mul_one]; exact e⟩) ⟨s, h⟩
  obtain ⟨y, hy⟩ := v236714 (Ideal.quotientMap _ r.ι (w487574 (p := p) _)) (Ideal.quotientMap_injective' fun s h =>
    Ideal.mem_span_singleton.2 (st s (Ideal.mem_span_singleton.1 h))) ((Ideal.Quotient.mk _).comp x) fun f =>
      let ⟨s, h⟩ := (r.res.2.2.2 _).1 (w530770 f); ⟨Ideal.Quotient.mk _ s, (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 h)).symm⟩
  choose τ hτ using fun i => Ideal.Quotient.mk_surjective (y (a.t i))
  obtain ⟨x₁, ⟨rfl, -⟩, -⟩ := w942729 _ _ P.2 (Ideal.mem_span_singleton_self _) y τ hτ
  have m1 : v974137 (Ideal.span {(p : r.O)}) (r.ι.comp x₁) x := fun f => Ideal.Quotient.eq.1 (DFunLike.congr_fun hy f).symm
  choose w hw using fun i => Ideal.mem_span_singleton.1 (m1 (a.t i))
  choose D J w513829 using fun i : Fin m ⊕ Fin e.s.N × Fin e.s.N => (w952944 r).1 (Sum.elim w (fun q : _ × _ => g q.1 q.2) i) (by
    rcases i with i | q
    · exact IsAlgebraic.of_smul (y := (p : r.ι.range)) (mem_nonZeroDivisors_of_ne_zero fun z => w382319.1.ne_zero
        (congrArg Subtype.val z)) ((hw i ▸ (al i).sub (isAlgebraic_algebraMap (⟨_, x₁ (a.t i), rfl⟩ : r.ι.range)) :
          IsAlgebraic r.ι.range (p * w i)))
    · exact w741901 _ _)
  obtain ⟨w097175, iA, -, ad⟩ := w520074 r
  obtain ⟨j, d, w083718, hj⟩ : ∃ j d, 2 * j ≤ d ∧ ∀ i, r.τ.1 ^ j * Sum.elim w (fun q : _ × _ => g q.1 q.2) i ∈ r.A d :=
    ⟨∑ i, J i, 2 * ∑ i, J i + ∑ i, D i, by omega, fun i => by
      obtain ⟨c, e⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (fun i _ => (J i).zero_le) (Finset.mem_univ i))
      have := Finset.single_le_sum (fun i _ => (D i).zero_le) (Finset.mem_univ i)
      exact w097175 (show D i ≤ _ by omega) (by rw [e, pow_add, mul_assoc]; exact mul_mem (w678882.w546603 r _ _) (w513829 i))⟩
  obtain ⟨u, π, hu, hπ, pd', -⟩ := ad d j w083718
  have := pd'.2.2.1
  have w350519 : ∀ z : r.O, π.1 * (r.τ.1 ^ j * z) = p * z := fun z => by
    rw [hπ, mul_assoc, ← mul_assoc _ _ z, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  have le : ∀ (v : r.A d) z, v.1 = p * z → Ideal.span {v} ≤ (Ideal.span {(p : r.O)}).comap (r.A d).subtype := fun v z h =>
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton.2 ⟨z, h⟩)
  obtain ⟨x₂, ⟨w066881, t2⟩, -⟩ := o.w368920 _ _ (w956932 pd'.2.2.2.2.1) (Ideal.mem_span_singleton.2 ⟨⟨_, w678882.w546603 r d j⟩, Subtype.ext
    (by simpa using (w350519 1).symm)⟩) ((r.ι.codRestrict _ (iA d)).comp x₁) (fun i => ⟨_, iA d (x₁ (a.t i))⟩ + π * ⟨_, hj (.inl i)⟩)
    fun i => Ideal.mem_span_singleton.2 ⟨_, add_sub_cancel_left _ _⟩
  obtain rfl : (r.A d).subtype.comp x₂ = x := (o.w368920 _ _ w382319.2 (Ideal.mem_span_singleton_self _) _ _ fun i => m1 _).unique
    ⟨fun f => le π _ hπ (w066881 f), fun i => (congrArg Subtype.val (t2 i)).trans ((congrArg (r.ι (x₁ (a.t i)) + ·)
      ((w350519 _).trans (hw i).symm)).trans (add_sub_cancel _ _))⟩ ⟨m1, fun _ => rfl⟩
  obtain ⟨⟨Y, t, -⟩, ty2⟩ := ty _ _ π _ x₂ pd' w066881
  have w959806 := (ty2 Y t).1
  have w269608 : w568236 e.H a _ (r.ι.comp x₁) _ _ := w378780 t (r.A d).subtype (le u _ hu)
  obtain ⟨G₁, w747348, -⟩ := (fb _ r.φ₁ x₁ P l').1
  have w654381 := w179757 w959806 (r.A d).subtype
  have c1 := w040872 c (w665366 (((fb _ _ _ w382319 w174256).2 _ (w529939 w747348 r.ι r.w857491.2.1)).2.2 _ _ _ b w269608) (w433939 w654381))
  obtain ⟨G', hG'⟩ := ((W.v424036 P).w549671 wn).2.1
  obtain ⟨c₀, hc⟩ := ext r _ ((Y.map (r.A d).subtype)⁻¹ * g) G₁ G' d j (fun s t => by
    rw [← w769529 (w433939 w959806), mul_apply, Finset.mul_sum]
    exact sum_mem fun q _ => mul_left_comm (Y⁻¹ s q).1 _ _ ▸ mul_mem (Y⁻¹ s q).2 (hj (.inr (q, t)))) (by
      rw [c1, mul_assoc, ← Matrix.map_mul, hG']
      ext s t
      simp [mul_apply, one_apply, apply_ite r.ι, mul_comm])
  have a0 : w231902 e.H ⊤ c₀ := (W.v424036 P).w274352 r.ι inj (hc ▸ w939312 (w860305 w654381) ⟨w109143, fun _ _ _ => trivial⟩)
  have c0 : w697109 r.φ₁ G G₁ c₀ := Matrix.map_injective inj (by
    rw [hc] at c1
    simp only [Matrix.map_mul]
    exact c1.trans (congrArg (· * _) (Matrix.ext fun s t => DFunLike.congr_fun r.w857491.2.1 _)))
  obtain ⟨⟨f, k⟩, ⟨F, Y₁, t1, e1⟩, -⟩ := W.move o P l' (fun s h => st s (Ideal.mem_span_singleton.1 (w382937.isPrime.mem_of_pow_mem p
    (Ideal.mem_span_singleton.2 (by simpa using map_dvd r.ι h))))) w747348 wn (w860305 a0) (w665366 c0 (w433939 a0))
  have w741447 := v592540 W.hp.1 W.hp.2 w382319
  have t1 := w378780 t1 r.ι (w487574 _)
  have w894543 : v974137 (Ideal.span {(p : r.O)}) (r.ι.comp f) ((r.A d).subtype.comp x₂) := fun s => by
    simpa only [sub_sub_sub_cancel_right] using sub_mem (m1 s) (t1.1 s)
  obtain ⟨Y', t', -⟩ := (ty _ _ _ _ _ w741447 w894543).1
  obtain ⟨a1, -, -, co⟩ := (ty _ _ _ _ _ w741447 t1.1).2 _ t1
  refine ⟨f, k, F, (a1.1.1.mul_right_cancel ?_ : Y' = g * k.map r.ι) ▸ t'⟩
  rw [(ty _ _ _ _ _ w741447 m1).1.unique (co _ _ w894543 t') w269608, mul_assoc, ← Matrix.map_mul, e1, w769529 (w433939 a0), ← hc, Matrix.mul_inv_rev,
    mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det g).1 w109143.1), nonsing_inv_nonsing_inv _ (w433939 w654381)]))))
end w581521.w380013.w559729
