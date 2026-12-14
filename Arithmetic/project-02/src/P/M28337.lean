import P.M31586
import P.M33677
import P.M62624

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field
open w541206 w541206.v476208
open HahnSeries (single)

theorem w015977 {R : Type} [CommRing R] (d : ℕ) (y : R⸨X⸩) :
    single (-1 : ℤ) (1 : R) ^ d * (single (1 : ℤ) (1 : R) ^ d * y) = y := by
  rw [← mul_assoc, ← mul_pow, HahnSeries.single_mul_single, neg_add_cancel, one_mul, HahnSeries.single_zero_one,
    one_pow, one_mul]

theorem w871564 {R S : Type} [CommRing R] [CommRing S] (τ : R →+* S) (n : ℤ) (a : R) :
    w730568 τ (single n a) = single n (τ a) := HahnSeries.map_single τ.toAddMonoidHom.toZeroHom

theorem w087117 : w180420 := by
  intro c cl pl w510753 on pa F K _ _ _ _ g D j hj
  obtain ⟨s, u, w048101, w020529, hs1, -, hu1, hR⟩ := pa F K g D j hj
  have w800715 : ∀ n < 1, (j s).coeff n = 0 := fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (hs1 ▸ hn)
  have hμ : (j s).coeff 1 ≠ 0 := hs1 ▸ HahnSeries.coeff_order_eq_zero.not.2 fun h => by simp [h] at hs1
  obtain ⟨Ψ, ⟨hΨ, w198739⟩, -⟩ := c.w930249.w168787 F (Units.mk0 _ hμ) (j s) rfl w800715
  have hΦ := (((c.w930249.w700253 F).2 _).2 Ψ hΨ).1
  have hΦs : Ψ.symm (j s) = single 1 1 := by rw [← w198739, Ψ.symm_apply_apply]
  generalize Ψ.symm = Φ at hΦ hΦs
  have hconst : ∀ a : F, Φ (j (algebraMap F K a)) = single 0 a := fun a => by
    rw [j.commutes, Φ.commutes, w752861]
  have w107972 : ∀ f ∈ D.ring D.φ.1, (Φ (j f)).coeff 0 = (j f).coeff 0 := fun f hf => w757659 hΦ (hR f hf).1
  have hunit : IsUnit (⟨_, (hR u w020529).2.1⟩ : D.O) := (D.v176407 _).2 hu1
  obtain ⟨e, he⟩ := hunit.exists_left_inv
  obtain ⟨E, hE⟩ := w030700 ((Φ : F⸨X⸩ →+* F⸨X⸩).comp (j : K →+* F⸨X⸩)) D.O (D.ring D.φ.1) hΦs w020529
    ⟨e, e.2, (congrArg (e.1 * ·) (w107972 u w020529)).trans (congrArg Subtype.val he)⟩
    (fun f hf => ⟨(w807035 hΦ _).symm ▸ (hR f hf).1, (w107972 f hf).symm ▸ (hR f hf).2.1⟩)
    (fun a ha => ⟨_, (D.w322239 _).2 ⟨a, ha⟩, hconst a⟩)
    (fun f hf h => (hR f hf).2.2 ((w107972 f hf).symm.trans h))
  replace hE : ∀ f, w730568 D.O.subtype (E f) = Φ (j f) := hE
  have w734129 : ∀ f n, ((E f).coeff n : F) = (Φ (j f)).coeff n := fun f n => congrArg (·.coeff n) (hE f)
  have hinj : Function.Injective (w730568 D.O.subtype) := fun y z h =>
    HahnSeries.ext (funext fun n => Subtype.ext (congrArg (·.coeff n) h))
  have w845739 : E ⟨s, w048101⟩ = single 1 1 := hinj (by rw [hE, w871564]; exact hΦs)
  have w131366 : ∀ a : D.O, E ⟨_, (D.w322239 _).2 a⟩ = single 0 a := fun a =>
    hinj (by rw [hE, w871564]; exact hconst a)
  have w472461 : ∀ f, 0 ≤ (w730568 D.τ (E f)).order := fun f => by
    by_contra h
    have h0 : (E f).coeff (w730568 D.τ (E f)).order = 0 := Subtype.ext <| (w734129 f _).trans <|
      HahnSeries.coeff_eq_zero_of_lt_order ((not_le.1 h).trans_le ((w807035 hΦ _).symm ▸ (hR f f.2).1))
    have h1 : (w730568 D.τ (E f)).coeff (w730568 D.τ (E f)).order = 0 := (congrArg D.τ h0).trans (map_zero _)
    simp [HahnSeries.coeff_order_eq_zero.1 h1] at h
  have hs' : w730568 D.τ (E ⟨s, w048101⟩) = single 1 1 := by rw [w845739, w871564, map_one]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible D.O
  obtain ⟨hD, w762077⟩ := D.w415461 cl w510753 on
  obtain ⟨j₀, w095346⟩ := v883496 D.v040221 w762077 ((w730568 D.τ).comp E) (fun f hf => by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 (D.w871456 w510753 hπ ▸ RingHom.mem_ker.2 hf)
      have hτ : D.τ π = 0 := not_not.1 fun h => hπ.not_isUnit ((w234415 D.w732058 π).1 h)
      rw [RingHom.comp_apply, map_mul, map_mul, w131366, w871564, hτ, map_zero, zero_mul])
    ⟨s, w048101⟩ (by rw [RingHom.comp_apply, hs']; simp) fun r h => by
      rw [RingHom.comp_apply, RingHom.comp_apply, hs'] at h
      have h1 := congrArg HahnSeries.order h
      rw [HahnSeries.order_mul (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h),
        HahnSeries.order_single one_ne_zero, HahnSeries.order_one] at h1
      linarith [w472461 r]
  replace w095346 : ∀ f, j₀ (D.v040221 f) = w730568 D.τ (E f) := w095346
  let j' : D.L →ₐ[D.κ] D.κ⸨X⸩ := ⟨j₀, fun a => by
    obtain ⟨a, rfl⟩ := D.w732058 a
    rw [w752861, ← w871564, ← w131366, ← w095346, D.w946489]
    rfl⟩
  have hj' : ∀ f, j' (D.v040221 f) = w730568 D.τ (E f) := w095346
  have hs'' : (j' (D.v040221 ⟨s, w048101⟩)).order = 1 := by rw [hj', hs', HahnSeries.order_single one_ne_zero]
  refine ⟨_, Φ, D.τ, j', hΦ, D.w732058, ⟨_, hs''⟩, fun f hf => ⟨?_, ?_⟩⟩
  · refine D.w809749 cl pl w510753 on j hj j' ⟨s, w048101⟩ ⟨u, w020529⟩
      (fun f => hj' f ▸ ⟨w472461 f, (E f).coeff 0, ((w734129 f 0).trans (w107972 f f.2)).symm, rfl⟩) (hs'' ▸ one_pos) ?_
      (fun f hf => (hR f hf).2.2) f hf
    have h0 : (E ⟨u, w020529⟩).coeff 0 = ⟨_, (hR u w020529).2.1⟩ := Subtype.ext ((w734129 _ 0).trans (w107972 u w020529))
    rw [hj']
    exact (w234415 D.w732058 _).2 (h0 ▸ hunit)
  · obtain ⟨d, hd⟩ := D.w649057 pl w510753 j hj.1 (Or.inl rfl) w048101 (fun _ => w800715 0 one_pos) f.2 hf
    have w418967 : D.v040221 ⟨_, hd⟩ = D.v040221 ⟨s, w048101⟩ ^ d * D.ρ f := by
      rw [v760493.v040221, RingHom.comp_apply, RingHom.comp_apply, ← map_pow, ← map_mul]
      rfl
    refine ⟨single (-1) 1 ^ d * E ⟨_, hd⟩, ?_, ?_⟩
    · rw [← w877939, map_mul, map_pow, w871564, map_one, hE, map_mul, map_mul, map_pow, map_pow, hΦs,
        w015977]
    · rw [← w877939, map_mul, map_pow, w871564, map_one, ← hj', w418967, map_mul, map_pow, hj', hs',
        w015977]

end w439130.w705092.Field
