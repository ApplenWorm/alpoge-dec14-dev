import P.M48657
import P.M90223
import P.M25418
import P.M42346
import P.M04871

set_option autoImplicit false
noncomputable section
namespace w399838.w814828.w882135
open Matrix w581521 w581521.w380013 w060607 w399838.K
variable {R n l : ℕ} {ι : Type} {v : ι → w295602 n ℂ}

theorem v361618 {x : w295602 n ℂ} : x ∈ Submodule.span ℂ (Set.range v) ↔ ∀ φ : w295602 n ℂ, (∀ t, φ ⬝ᵥ v t = 0) → φ ⬝ᵥ x = 0 := by
  refine ⟨fun h φ a => Submodule.span_induction (p := fun x _ => φ ⬝ᵥ x = 0) (by rintro _ ⟨t, rfl⟩; exact a t) (dotProduct_zero _)
    (fun _ _ _ _ p q => by rw [dotProduct_add, p, q, add_zero]) (fun c _ _ p => by rw [dotProduct_smul, p, smul_zero]) h,
    fun h => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ x).1 fun f hf => ?_⟩
  obtain ⟨φ, rfl⟩ := (dotProductEquiv ℂ (Fin n)).surjective f
  exact h φ fun t => (Submodule.mem_dualAnnihilator _).1 hf _ (Submodule.subset_span ⟨t, rfl⟩)
theorem w666946 {k : Type} [Field k] (f : k →+* ℂ) {S : Set (w295602 n k)} {W : Submodule ℂ (w295602 n ℂ)} (h : ∀ x ∈ S, f ∘ x ∈ W) {x}
    (hx : x ∈ Submodule.span k S) : f ∘ x ∈ W := Submodule.span_induction (p := fun x _ => f ∘ x ∈ W) h
  ((show f ∘ (0 : w295602 n k) = 0 from funext fun _ => map_zero f) ▸ W.zero_mem)
  (fun x y _ _ p q => (show f ∘ (x + y) = f ∘ x + f ∘ y from funext fun _ => map_add f _ _) ▸ W.add_mem p q)
  (fun c x _ p => (show f ∘ (c • x) = f c • f ∘ x from funext fun _ => map_mul f _ _) ▸ W.smul_mem _ p) hx
theorem w254049 {U : w508236 n} (h : w424436.w496833 R U) : Submodule.span ℂ (v337716 '' (w398963 U : Set (w295602 n ℝ))) =
    Submodule.span ℂ (Set.range fun t : {x // x ∈ U ∧ w424436.w734571 R x} => v337716 (w729349 t.1)) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨y, hy, rfl⟩
    refine w666946 Complex.ofRealHom ?_ hy
    rintro _ ⟨x, hx, rfl⟩
    exact w666946 (Complex.ofRealHom.comp (Rat.castHom ℝ)) (fun x a => Submodule.subset_span
      (Set.mem_range_self (f := fun t : {x // x ∈ U ∧ w424436.w734571 R x} => v337716 (w729349 t.1)) ⟨x, a⟩)) (h hx)
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨_, t.2.1, rfl⟩, rfl⟩
theorem w139283 {β : Type} [v405338 ℂ β] {S : Unit × β → Prop} (b : w524132 R) (c : v811181 ℂ β ≤ R) (h : w671894 R S) {x} (hx : S ((), x)) :
    ∃ y, S ((), y) ∧ w436018 ℂ (A 3 R) y :=
  have z : ∀ R, v811181 ℂ Unit ≤ R := fun _ => Fintype.card_empty.trans_le (Nat.zero_le _)
  let ⟨y, p, q⟩ := (v783589.w180934 Unit β R b (z _) c _ h () () x hx).1
  ⟨y, p, fun j => w758391 (v783589.w761550.1 Unit β _ (w693945.w641148 b) (z _) (w693945.v381367 c) () y (fun j => j.elim) q j) w693945.w400815.le⟩
set_option synthInstance.maxSize 99999 in
set_option synthInstance.maxHeartbeats 300000 in
theorem w038688 (b : w524132 R) (H : w692049.w555103 n l) (L : w148367 n) (h1 : v721114 H.L R) (h2 : v721114 L R) (w573381 : ∀ t, w424436.w734571 R (v t)) :
    v811181 ℂ (w427199 n ℂ) ≤ A 30 R ∧ w671894 (A 30 R) fun p : Unit × w427199 n ℂ => p.2.det ≠ 0 ∧
      (∀ x, p.2 * ad H.L ℂ x = ad L ℂ (p.2 *ᵥ x) * p.2) ∧
      ∀ x : w295602 n ℂ, (∀ i, H.wt i ≠ 0 → x i = 0) → ∀ φ : w295602 n ℂ, (∀ t, φ ⬝ᵥ v t = 0) → φ ⬝ᵥ p.2 *ᵥ x = 0 := by
  have := v783589.w303121.w975141 b
  have : w219439 (w975141 b) n 0 := ⟨h1.1⟩
  have z : ∀ {L : w148367 n}, v721114 L R → ∀ k, w779472 ℂ (w975141 b) ((L.c k).map (Int.cast : ℤ → ℂ)) 0 := fun h k =>
    ⟨fun y => w511838 (h.2 k y.1 y.2.1) (P.v224196 b)⟩
  have := z h1
  have := z h2
  have : ∀ t, w779472 ℂ (w975141 b) (v t) 0 := fun t => ⟨fun y => w573381 t y.1⟩
  clear z
  unfold ad
  exact ⟨o097893 (w975141 b) _ 30, w946645 (w975141 b) 30⟩
theorem w095447 (w763651 : w380013.w937554) : w454527 (A 34) := fun D 𝔱 R w996693 b => by
  obtain ⟨-, l, H, P, m1, w066881, -, w894543, w258653⟩ := w763651 D 𝔱 w996693 b.2.1
  have B := b.1.1
  obtain ⟨H', e, σ, s, β, u, sh, m⟩ := w476069.w102136 m1 b.1.2.1.1 (w476069.w794091 B)
  have s' : v721114 H'.L (A 1 R) := w920146 s (w476069.w682385 B (by have := w476069.w794091 B; omega))
  rw [w254049 b.2.2.1] at w258653 ⊢
  obtain ⟨c, d⟩ := w038688 (v := fun t : {x // x ∈ 𝔱 ∧ w424436.w734571 R x} => v337716 (w729349 t.1)) (w693945.w641148 B) H' D.L s' (w920146 b.1.2.1 (w693945.v381367 le_rfl))
    fun t i => w758391 ((congrArg (w123946 R) (Complex.ofReal_ratCast _)).mpr (w584625 (t.2.2 i))) (w693945.v381367 le_rfl)
  obtain ⟨P', ⟨p1, p2, w042049⟩, a⟩ := w139283 (w693945.w641148 (w693945.w641148 B)) c d (x := P * β) ⟨((isUnit_iff_isUnit_det _).1 (w066881.mul u)).ne_zero,
    fun x => by rw [mul_assoc, m, ← mul_assoc, w894543, mulVec_mulVec, mul_assoc], fun x hx => v361618.1 (mulVec_mulVec x P β ▸
      w258653 _ fun i hi => show ∑ j, β i j * x j = 0 from Finset.sum_eq_zero fun j _ => (eq_or_ne (H.wt j) 0).elim
        (fun z => mul_eq_zero_of_left (sh i j (by rwa [z, sub_zero])) _) fun z => mul_eq_zero_of_right _ (hx j (e ▸ z)))⟩
  exact ⟨l, H', P', w920146 s' (w693945.w743159 (by omega)), fun i j => w758391 (a (i, j, ())) (by rw [w693945.w400815, w693945.w400815]), σ,
    (isUnit_iff_isUnit_det _).2 p1.isUnit, p2, fun x hx => v361618.2 (w042049 x hx)⟩
theorem v888235 {F : ℕ → ℕ} {S : w911996} (w644784 : w380013.w460388) (w763651 : w380013.w937554) (g : w265480 F) (nm : w451509 F S) (sl : w424436.w243879 F)
    (mod : M.v824674 F S fun R 𝒢 => ∀ a ∈ 𝒢, w399838.C.w294455 R a) (all : M.w588762 F S) : w007045 (w733626 F) S :=
  w233055 g v783589.w085240 v783589.w397363 w644784 (fun D R s => (nm.nm D 3 R s ⟨by omega, dvd_rfl, P.v224196 s.1⟩).r) sl (w095447 w763651) (w349825 g (by omega)) mod all

end w399838.w814828.w882135
