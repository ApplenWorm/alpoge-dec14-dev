import P.M55265
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w442963
open MvPowerSeries w380013 w380013.w442963 TensorProduct
open Ideal (span mem_span_singleton)

theorem w196042 {S V : Type} [CommRing S] [IsDomain S] [CommRing V] {f : S →+* V} (hf : f.Etale) {h : S} (h0 : h ≠ 0) {x : V}
    (e : f h * x = 0) : x = 0 := by
  algebraize [f]
  exact (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := V) (mem_nonZeroDivisors_of_ne_zero h0)).right_eq_zero_of_smul e

theorem w911475 {S V : Type} [CommRing S] [IsDomain S] [CommRing V] [Nontrivial V] {f : S →+* V} (hf : f.Etale) (u : V)
    (H : ∀ (T : Type) [CommRing T] (a b : V →+* T), a.comp f = b.comp f → a u = b u) : ∃ h a, h ≠ 0 ∧ f h * u = f a := by
  algebraize [f]
  let K := FractionRing S
  have inj := Algebra.TensorProduct.includeRight_injective (B := V) (IsFractionRing.injective S K)
  obtain ⟨N, _, _, ι, hι, c⟩ : ∃ (N : Type) (_ : CommRing N) (_ : Algebra K N) (ι : V →+* N), Function.Injective ι ∧
      ∀ s, ι (f s) = algebraMap K N (algebraMap S K s) :=
    ⟨K ⊗[S] V, inferInstance, inferInstance, Algebra.TensorProduct.includeRight.toRingHom, inj, fun s =>
      (Algebra.TensorProduct.includeRight.commutes s).trans (IsScalarTower.algebraMap_apply S K _ s)⟩
  haveI := hι.nontrivial
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := N))
  have e : ι u ⊗ₜ[K] (1 : N) = 1 ⊗ₜ ι u := H (N ⊗[K] N) (Algebra.TensorProduct.includeLeftRingHom.comp ι)
    ((Algebra.TensorProduct.includeRight (R := K)).toRingHom.comp ι) (RingHom.ext fun s => by
      show ι (f s) ⊗ₜ[K] (1 : N) = 1 ⊗ₜ ι (f s)
      rw [c, Algebra.algebraMap_eq_smul_one, smul_tmul])
  have := congrArg (fun x => TensorProduct.rid K N (LinearMap.lTensor N l x)) e
  simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hl, one_smul] at this
  obtain ⟨a, h, h0, e⟩ := IsFractionRing.div_surjective (A := S) (l (ι u))
  refine ⟨h, a, nonZeroDivisors.ne_zero h0, hι ?_⟩
  rw [map_mul, this, ← e, c, c, ← Algebra.algebraMap_eq_smul_one, ← map_mul,
    mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors h0)]

theorem w566004 (w910061 : w748115) (e1 : w842124) (e2 : w914625) (w694113 : w258687) : w164138 := fun p W _ m U w V π u₀ hm w293545 w408590 => by
  have w368920 := (w694113 p W m U w).1 V π hm
  have one : ∀ u, (∀ z ∈ V.w380327, ∀ z' : V.S →+* W, z.comp π = z'.comp π → (p : W) ∣ z u - z' u) → ∀ z ∈ U.w380327, w353565 π z {u} →
      ∃ s r, IsUnit (z s) ∧ (p : V.S) ∣ π s * u - π r := by
    rintro u H z hz ⟨B, Q, _, _, θ, r, β, F, a1, a2, -, w560602, w531508⟩
    obtain ⟨b, hb⟩ := w531508 u rfl
    obtain ⟨X, _, i, y, w747348, w583709, w462446, w810668⟩ := w910061 p _ _ V.S π w.1 V.pad w368920 π V.pad.1
    have c : (p : X) ∣ i u - y u := (e1 p W m (ext V i w747348 w583709) w).2.2.2.1 (i u - y u) fun (ζ : X →+* W) h _ =>
      (H (ζ.comp i) h (ζ.comp y) (by rw [RingHom.comp_assoc, RingHom.comp_assoc, w462446])).trans (map_sub ζ _ _).symm.dvd
    obtain ⟨f, f1, f2⟩ := w368920
    have w207706 : ∀ s, f (w246276 p _ s) = w246276 p _ (π s) := RingHom.congr_fun f2
    haveI : Nontrivial (V.S ⧸ w584435 p V.S) := nontrivial_of_ne 1 0 fun e => one_ne_zero (v750018 V.pad.2 fun k => w442892.2
      (one_pow k (M := V.S) ▸ pow_dvd_pow_of_dvd ((w522315.2 1).1 e) k))
    obtain ⟨h, a, h0, e⟩ := w911475 f1 (w246276 p _ u) fun T _ a b e => by
      have z : (p : T) = 0 := by rw [← map_natCast a, w522315.v665726, map_zero]
      obtain ⟨g, ⟨g1, g2⟩, -⟩ := w810668 T (a.comp (w246276 p _)) (b.comp (w246276 p _)) (w309934 (i := 1) (by rw [pow_one, z]))
        (by rw [RingHom.comp_assoc, RingHom.comp_assoc, ← f2, ← RingHom.comp_assoc, ← RingHom.comp_assoc, e])
      have := map_dvd g c
      rw [map_natCast, z, zero_dvd_iff, map_sub, sub_eq_zero] at this
      exact (RingHom.congr_fun g1 u).symm.trans (this.trans (RingHom.congr_fun g2 u))
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective h
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    have d := e
    rw [w207706, w207706, ← map_mul, w522315.eq] at d
    replace d := map_dvd F d
    have w459039 : ∀ s, F (π s) = β (θ s) := RingHom.congr_fun w560602
    rw [map_natCast, map_sub, map_mul, w459039, w459039, ← hb, ← map_mul, ← map_sub] at d
    obtain ⟨c', hc⟩ := map_dvd r (a2 _ d)
    rw [map_natCast, map_sub, map_mul] at hc
    obtain ⟨s, s1, s2⟩ := (e2 p W m U w z hz).2 _ a1 a h (Ideal.mem_span_pair.2 ⟨-c', r b, by
      show _ + _ * r (θ h) = r (θ a)
      linear_combination hc⟩)
    obtain ⟨x, r', s2⟩ := Ideal.mem_span_pair.1 s2
    refine ⟨s, r', s1, (w522315.2 _).1 (w196042 f1 h0 ?_)⟩
    have := congrArg (fun t => f (w246276 p _ t)) s2
    simp only [map_add, map_mul, map_natCast, (w522315 (p := p) (R := V.S)).v665726, mul_zero, zero_add] at this
    rw [map_sub, map_mul, ← w207706, ← w207706]
    linear_combination f (w246276 p _ s) * e - this
  refine ⟨one u₀, fun H H' => ?_⟩
  let G := {u : V.S // (∀ z ∈ V.w380327, ∀ z' : V.S →+* W, z.comp π = z'.comp π → z u = z' u) ∧ ∀ z ∈ U.w380327, w353565 π z {u}}
  have step : ∀ u : G, ∃ (r : U.S) (v : G), u.1 = π r + p * v.1 := by
    rintro ⟨u, H, H'⟩
    let I : Ideal U.S := ⟨⟨⟨{s | ∃ r, (p : V.S) ∣ π s * u - π r}, fun ⟨r, a⟩ ⟨r', b⟩ => ⟨r + r', by
      convert dvd_add a b using 1; simp only [map_add]; ring⟩⟩, 0, by simp⟩, fun c s ⟨r, a⟩ => ⟨c * r, by
      convert a.mul_left (π c) using 1; simp only [smul_eq_mul, map_mul]; ring⟩⟩
    obtain ⟨r, v, e⟩ : 1 ∈ I := by
      by_contra h
      obtain ⟨M, hM, le⟩ := I.exists_le_maximal (mt (Ideal.eq_top_iff_one _).1 h)
      obtain ⟨z, hz, rfl⟩ := (e1 p W m U w).2.2.1 M hM
      obtain ⟨s, r, a, b⟩ := one u (fun z h z' e => by rw [H z h z' e, sub_self]; exact dvd_zero _) z hz (H' z hz)
      exact w.2.2.1.ne_top (Ideal.eq_top_of_isUnit_mem _ (le ⟨r, b⟩) a)
    rw [map_one, one_mul, sub_eq_iff_eq_add'] at e
    refine ⟨r, ⟨v, fun z h z' e' => w.2.1.1.left ?_, fun z hz => ?_⟩, e⟩
    · have := H z h z' e'
      simpa only [e, map_add, map_mul, map_natCast, show z (π r) = z' (π r) from RingHom.congr_fun e' r,
        add_right_inj] using this
    · obtain ⟨B, Q, _, _, θ, ρ, β, F, a1, a2, a3, w560602, w531508⟩ := H' z hz
      refine ⟨B, Q, _, _, θ, ρ, β, F, a1, a2, a3, w560602, ?_⟩
      rintro v rfl
      obtain ⟨b, hb⟩ := w531508 u rfl
      rw [e, map_add, map_mul, map_natCast, show F (π r) = β (θ r) from RingHom.congr_fun w560602 r, ← sub_eq_iff_eq_add',
        ← map_sub] at hb
      obtain ⟨c, hc⟩ := a2 _ ⟨_, hb⟩
      exact ⟨c, a3.left (by simpa only [hc, map_mul, map_natCast] using hb)⟩
  choose r v w573381 using step
  obtain ⟨L, hL⟩ := v950826 U.pad.2 (fun n => ∑ j ∈ Finset.range n, p ^ j * r (v^[j] ⟨u₀, H, H'⟩)) fun n => w442892.2 (by
    rw [Finset.sum_range_succ, sub_add_cancel_left, dvd_neg]; exact dvd_mul_right _ _)
  have a : ∀ n, u₀ = π (∑ j ∈ Finset.range n, p ^ j * r (v^[j] ⟨u₀, H, H'⟩)) + p ^ n * (v^[n] ⟨u₀, H, H'⟩).1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, map_mul, map_pow, map_natCast, Function.iterate_succ_apply']
      linear_combination ih + p ^ n * w573381 (v^[n] ⟨u₀, H, H'⟩)
  refine ⟨L, (sub_eq_zero.1 (v750018 V.pad.2 fun k => w442892.2 ?_)).symm⟩
  have := map_dvd π (w442892.1 (hL k))
  rw [map_pow, map_natCast, map_sub] at this
  convert dvd_add this (dvd_mul_right _ (v^[k] ⟨u₀, H, H'⟩).1) using 1
  linear_combination a k

end w581521.w556393.w442963
