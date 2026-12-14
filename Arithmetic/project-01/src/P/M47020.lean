import P.M93984
import P.M16555
import P.M51114
import P.M77072
set_option autoImplicit false

namespace w675311.B
open MvPolynomial NumberField w341306 w341306.w493630

theorem w999878.up {N n c c' : ℕ} {H H' : ℝ} {K J : Type} [Field K] [NumberField K] {G : J → v288669 N K} (l : c ≤ c') (l' : H ≤ H') :
    w769429 n c H G → w769429 n c' H' G := fun ⟨L, R, w674330, w399631, w514551, w532452, w760360, x, t, χ, a, b, d, e, f, g, h⟩ =>
  ⟨L, R, w674330, w399631, w514551, w532452, w760360, x, t, χ, a.trans l, b, d, e, f, g.trans l, fun α => w406144.w097175 l' (h α)⟩

theorem w999878.w514042 {N : ℕ} {A B J : Type} [CommRing A] [CommRing B] (f : A →+* B) (G : J → v288669 N A) (P) : w236494 (w910061 f G) P = f (w236494 G P) :=
  DFunLike.congr_fun (ringHom_ext' (RingHom.ext_int _ _) fun u => by simp [w236494, w910061, coeff_map] : w236494 (w910061 f G) = f.comp (w236494 G)) P

theorem w761434 : w639336 → w451000 → w557887 → w138530 → w737261 → w371781 → w929434 → w673136 := by
  intro o w221971 fb w456816 w733344 gt sp N n d q r
  obtain ⟨ι, _, G, hom, cf, w020667⟩ := w038967.v003294 (Fin N) (Fin q) d
  obtain ⟨e⟩ := w221971 N (N - (n + 1)) d (Fin q)
  have one_le : ∀ (F : Type) [Field F] [NumberField F], (1 : ℝ) ≤ |(discr F : ℝ)| := fun F _ _ => by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have w113447 : ∀ (F : Type) [Field F] [CharZero F] (O : ValuationSubring F) (y : ι → F), w206144 (N - (n + 1)) O (v892529 G y) ↔
      (∀ j α, aeval y ((G j).coeff α) ∈ O) ∧ ∃ l, O.valuation (aeval y (w236494 G (e.φ l))) = 1 := fun F _ _ O y => by
    rw [e.good F O (v892529 G y) fun j => (hom j).map _]
    exact and_congr (forall₂_congr fun j α => by rw [v892529, w910061, coeff_map]; rfl) (exists_congr fun l => by rw [v892529, w999878.w514042]; rfl)
  obtain ⟨c, hc⟩ := o.w208809 ι (fun c F _ _ y => Module.finrank ℚ F = r → ∀ M : ℕ, 0 < M → w369230 n d (v892529 G y) →
    (E.w932892 M fun O => w206144 (N - (n + 1)) O (v892529 G y)) → w769429 n c (c * ((M : ℝ) * |(discr F : ℝ)|) ^ c) (v892529 G y))
    (fun c c' le F _ _ y h hr M M0 p go => by
      have t : (1 : ℝ) ≤ M * |(discr F : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) (one_le F)
      exact w999878.up le (mul_le_mul (Nat.cast_le.2 le) (pow_le_pow_right₀ t le) (pow_nonneg (zero_le_one.trans t) _) c'.cast_nonneg)
        (h hr M M0 p go)) (by
    intro K _ _ y top
    by_cases w322294 : w369230 n d (v892529 G y)
    swap
    · obtain ⟨u, u0, h⟩ := gt N n d K (Fin q) ι y G top hom
      exact ⟨u, 0, u0, fun F _ _ y' k ne _ _ _ p => absurd (h F y' k ne p) w322294⟩
    obtain ⟨fa, R, _, _, x, g1, g2, w731638, w969539⟩ := w322294
    obtain ⟨pt, -, -, up⟩ := w733344 N d K R (Fin q) _ x fa.1 g1
    obtain ⟨⟨R', _, _, j, w526082⟩, up⟩ := up (AlgebraicClosure K) (algebraMap K _)
    obtain ⟨p, m, τ, π, ind, w837908, w309973, fr⟩ := fb N n d K R R' (Fin q) ι y _ x j top fa pt g2 w731638 w969539 w526082
    obtain ⟨u₀, w, u0, hw⟩ := w027281.den top τ
    replace hw : ∀ a, aeval y (w a) = aeval y u₀ * τ a := fun a => (hw a).symm.trans (mul_comm _ _)
    obtain ⟨u', a', w780697, h1⟩ := w456816 K ι e.t p m y (fun l => w236494 G (e.φ l)) τ π top ind w837908 (fun O v => by
      have t : ((∀ i, y i ∈ O) ∧ w206144 (N - (n + 1)) O (v892529 G y)) ↔
          (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (w236494 G (e.φ l))) = 1 :=
        and_congr_right fun h => (w113447 K O y).trans (and_iff_right fun _ _ => v509008 v h _)
      have := fr O v
      rwa [t] at this) u₀ w r hw
    obtain ⟨u, u1, h2⟩ := sp N n d K (Fin q) ι y G top hom p τ u₀ w R' _ hw (up R' j w731638 w526082).1 (w526082.2.2.trans g2) w309973
    obtain ⟨b', h2⟩ := h2 r
    obtain ⟨c, w756057, h3⟩ := v952775 a' one_pos b'
    refine ⟨u * u' * u₀, c, by rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero u1 w780697) u0, fun F _ _ y' h ne hr M M0 p' go => ?_⟩
    rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at ne
    obtain ⟨H, H1, l1, w079641⟩ := h3 M |(discr F : ℝ)| M0 (one_le F)
    rw [Nat.mul_one] at l1
    refine w999878.up w756057 w079641 (h2 F y' H hr H1 h (by rw [map_mul]; exact mul_ne_zero ne.1.1 ne.2) (fun a => w406144.w097175 (l1 _ (h1 F y' M hr M0 h
      (by rw [map_mul]; exact mul_ne_zero ne.1.2 ne.2) (fun O v => ((w113447 F O y').1 (go O v)).imp_left fun k i => ?_) a))
      (o.w988942 F _).1) p')
    obtain ⟨j, α, t⟩ := cf i
    have := k j α
    rwa [t, aeval_X] at this)
  refine ⟨c, fun K _ _ hr M G' M0 p go => ?_⟩
  obtain ⟨y, rfl⟩ := w020667 K G' p.1.1
  exact hc K y hr M M0 p go

end w675311.B
