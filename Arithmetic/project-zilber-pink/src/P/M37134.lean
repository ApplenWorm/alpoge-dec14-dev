import P.M78784
import P.M36713

set_option autoImplicit false
noncomputable section
namespace w228282.v542856
open Matrix Complex w810138 MvPolynomial w056784.v542856
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w454670 (w085608 : w952054) (m1 : w819929) (w066881 : w867821) (w894543 : w907858) (w258653 : w781981) (w743280 : w008834) (w399601 : w573018) (pu : w116636) (tr : w925875)
    (w747348 : w971503) (hb : w701186) (w097175 : w228282.v824674) (w914363 : w665054) (w959335 : w588623) {g r M N : ℕ} {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))}
    (G : w767388 g M c 𝒯) (w314287 : 0 < N) (w269440 : N ∣ M) (D : v974137 g r M ⊥)
    (sp : F.Spec (w982834 g r) D.θ D.w060384 D.v657442 D.w632472 (ex (1 / (2 * M ^ 2)))) {Γ : Subgroup (w467740 (g + r))}
    (h1 : ∀ γ ∈ Γ, w419489 γ) (hN : ∀ γ : w467740 (g + r), w419489 γ → (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) :
    F.v556251 (w982834 g r) D.w357546 = F.v556251 (w982834 g r) (F.w357546 (co M)) ∧ w771876 (w982834 g r) (w982834 g r) (co M) (v081207 (N : ℚ)⁻¹)
      D.w060384 (w575016 Γ) (w699632 Γ) (w166590 Γ) {Y | ∃ 𝔥 T, w668408 𝔥 T ∧ Y = v460018 𝔥 T} := by
  have H : v405338 := ⟨w085608.w586532, w085608.w524808, m1, w066881, w894543, w258653⟩
  have hΓ : w071406 Γ := ⟨h1, N, w314287, hN⟩
  have hM : 0 < M := G.w441847.1
  have s0 := D.symm
  have w841755 := hb g r M c 𝒯 G
  obtain ⟨⟨w942810, md'⟩, -⟩ := w097175 g r M c 𝒯 G
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w314287.ne'
  have w674330 := w985158 (g := g) (r := r) (inv_mul_cancel₀ n)
  have w399631 := w985158 (g := g) (r := r) (mul_inv_cancel₀ n)
  have w942729 := fun t T (h : T ∈ w982834 g r) => (H.w772522 t h).1
  have u0 : ∀ 𝔥 : Lie (g + r), v482476 g ⊥ ≤ 𝔥 := fun 𝔥 => LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 h]; simp)
  have w382967 : F.v556251 (w982834 g r) D.w357546 = F.v556251 (w982834 g r) (F.w357546 (co M)) := (funext fun W => propext (by
    have := ((w914363 g r M c 𝒯 G ⊥ D).2.1 ⊤).2.1 W
    rw [Subfield.coe_top] at this
    refine this.trans (and_iff_left_of_imp fun cl T t => ?_)
    rw [(((w743280 g r).2.2 T (w042137 cl t)).2.2.2.2.2 ⊥ s0).2.2.2]
    rintro _ ⟨S, h, rfl⟩
    obtain rfl : S = 0 := by simpa [w821985] using h
    simpa [v394629] using t))
  obtain ⟨-, e2, -⟩ := w708926 w382967 D.w060384
  have w384715 : ∀ δ ∈ w457624 g r M, ∃ γ ∈ Γ, ∀ T ∈ w982834 g r, v081207 (N : ℚ)⁻¹ (v089970 γ.1 T) = v089970 δ.1 (v081207 (N : ℚ)⁻¹ T) := by
    have k : ∀ δ : w467740 (g + r), w419489 δ → w217070 (2 * M) (w769232 δ.1) 1 →
        ∃ γ ∈ Γ, ∀ T ∈ w982834 g r, v081207 (N : ℚ)⁻¹ (v089970 γ.1 T) = v089970 δ.1 (v081207 (N : ℚ)⁻¹ T) := fun δ p h => by
      obtain ⟨γ₀, b, κ, d⟩ := H.v989340 p
      obtain ⟨γ, e, k⟩ := H.lift N d
      exact ⟨γ, hN γ e.w462907 (k (w047994.w628060 (w269440.mul_left 2) (H.w603103 d ▸ h))), fun T t => H.v796793 w314287 d e t⟩
    intro δ hδ
    rcases (w841755.w602365 δ hδ).1 with h | ⟨rfl, h⟩
    · exact k δ ((w841755.mem δ).1 hδ).1 h
    · let m : w467740 (g + 0) := ⟨-1, SymplecticGroup.neg_mem (Submonoid.one_mem _)⟩
      obtain ⟨γ, x, y⟩ := k (m * δ) (fun j => j.elim0) fun i j => by
        have e : (w769232 (m * δ).1 - 1) i j = -(w769232 δ.1 - -1) i j := by
          simp [m, w769232]; ring
        rw [e]; exact (h i j).neg_right
      refine ⟨γ, x, fun T t => ?_⟩
      rw [y T t, H.w939312 (fun j => j.elim0) (fun j => j.elim0) (w942729 _ T t), w411693 m.1,
        show v886128 m.1 = -1 by rw [← w047994.w545080, ← w047994.w347149]]
      exact ((H.w079641 _).2.2.1 _).2
  have w379032 : ∃ S : Set (w467740 (g + r)), S.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ S, γ' ∈ Γ ∧
      γ'⁻¹ * γ ∈ v062926 H fun T => co M (v081207 (N : ℚ)⁻¹ T) := by
    obtain ⟨S, w427920, w460362⟩ := v302180 (g := g) (r := r) (N * N) (Nat.mul_pos w314287 w314287) w419489
    obtain ⟨S', rp'⟩ := w841755.fin
    have : ∀ δ : w467740 (g + r), ∃ γ : w467740 (g + r), w419489 δ → w419489 γ ∧
        ∀ T ∈ w982834 g r, v081207 (N : ℚ)⁻¹ (v089970 γ.1 T) = v089970 δ.1 (v081207 (N : ℚ)⁻¹ T) := fun δ => by
      by_cases p : w419489 δ
      · obtain ⟨γ₀, b, κ, d⟩ := H.v989340 p
        obtain ⟨γ, e, -⟩ := H.lift N d
        exact ⟨γ, fun _ => ⟨e.w462907, fun T t => H.v796793 w314287 d e t⟩⟩
      · exact ⟨1, fun q => absurd q p⟩
    choose u hu using this
    refine w884984 (w427920.image2 (fun a b => a * u b) S'.finite_toSet) fun γ m => ?_
    obtain ⟨γ', a, b, d, -⟩ := w460362 γ (hΓ.1 γ m)
    have w855738 := w419489.mul (w419489.v308409 b) (hΓ.1 γ m)
    obtain ⟨δ, p, k⟩ := H.drop w314287 w855738 d
    obtain ⟨δ', x, y, w⟩ := (rp' δ p).2
    refine ⟨_, Set.mem_image2_of_mem a x, ?_⟩
    rw [_root_.mul_inv_rev, mul_assoc]
    refine ⟨w419489.mul (w419489.v308409 (hu δ' y).1) w855738, fun T t => ?_⟩
    have t1 := H.w688049 (w419489.v308409 (hu δ' y).1) (H.w688049 w855738 t)
    have := (hu δ' y).2 _ t1
    rw [(H.w860305 (hu δ' y).1 (H.w688049 w855738 t)).1, k T t] at this
    have q := ((w841755.mem _).1 w).2 _ (w942729 (N : ℚ)⁻¹ T t)
    rwa [H.w939312 p (w419489.v308409 y) (w942729 _ T t), this, (H.w860305 y (w942729 _ _ t1)).2, ← H.w939312 w855738 (w419489.v308409 (hu δ' y).1) t] at q
  obtain ⟨e, e0, w574703⟩ := wt H w085608.w075484 G.w441847 (θ := fun T => co M (v081207 (N : ℚ)⁻¹ T)) fun T t x => by
    rw [w521492 w747348 (w942729 _ T t), (H.w772522 _ t).2.1]
  have s1 : ∀ S', D.w060384 S' ↔ ∃ Y ∈ {Y | ∃ 𝔥 T, w668408 𝔥 T ∧ Y = v460018 𝔥 T}, S' = up (w982834 g r) (co M) (v081207 (N : ℚ)⁻¹) Y := by
    intro S'
    constructor
    · rintro ⟨𝔥, T, a, -, rfl⟩
      obtain ⟨w643958, x, y⟩ := w929683 H w743280 pu N a
      refine ⟨_, ⟨w643958, _, x, rfl⟩, ?_⟩
      rw [w101385 H w841755 fun T t => w942729 _ T t.1, ← y, Set.image_image]
      simp only [w674330, Set.image_id']
    · rintro ⟨_, ⟨𝔥, T, a, rfl⟩, rfl⟩
      obtain ⟨w643958, x, y⟩ := w929683 H w743280 pu (N : ℚ)⁻¹ a
      exact ⟨w643958, _, x, u0 _, by rw [w101385 H w841755 fun T t => w942729 _ T t.1, y]⟩
  obtain ⟨τ, hτ⟩ := (w085608.w079153 g).2.2.2
  obtain ⟨𝔭, -, hp⟩ := (w743280 g r).2.1
  obtain ⟨p1, p2, w042049⟩ := hp _ (H.v509008 hτ 0 isSymm_zero)
  refine ⟨w382967, w177024 w085608.w398042 w085608.w177008 tr (a := fun γ : w467740 (g + r) => v089970 γ.1) (Γ := Γ) (σ := v081207 (N : ℚ)⁻¹) (R := w166590 Γ)
    (w085608.w602140 _ _ _ _ _ md').1 (e2 (w085608.w913482 _ _ _ _ _ _ _ _ _ D.model sp).1) md'.ne
    (w942729 _) ((s1 _).2 ⟨_, ⟨𝔭, _, p1, p2.symm⟩, rfl⟩)
    (fun T t => ⟨w047994.v834731 H.w079641 T, fun γ a => ⟨H.w688049 (hΓ.1 γ a) t, fun δ b => H.w939312 (hΓ.1 γ a) (hΓ.1 δ b) t⟩⟩)
    (fun _ _ _ => Iff.rfl) (fun γ a W h => w094136 H w747348 w841755 hM w269440 (hΓ.1 γ a) h)
    (w379032.imp fun S h => ⟨h.1, fun γ a => (h.2 γ a).imp fun _ b => ⟨b.1, b.2.1, b.2.2.2⟩⟩) (fun p a q b h => ?_) ?_ ?_
    {Y | ∃ 𝔥 T, w668408 𝔥 T ∧ Y = v460018 𝔥 T} ?_ (fun S => ⟨?_, ?_⟩) fun S' _ => s1 S'⟩
  · obtain ⟨δ, x, y⟩ := w841755.sep _ (w942729 _ p a) _ (w942729 _ q b) h
    obtain ⟨γ, u, w⟩ := w384715 δ x
    exact ⟨γ, u, by rw [← w399631 q, y, ← w p a, w399631]⟩
  · rintro _ ⟨k, s, f, hf, rfl⟩
    have w136914 : v601406 Γ k (∑ μ ∈ s, f μ) := fun γ a T t => by
      simp only [Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ m => (hf μ m).inv γ a T t
    refine ⟨?_, fun γ a T t h => by rw [w136914 γ a T t, h, mul_zero]⟩
    have w := w508862 w520105 (d := 0) (w220141 (Q := Set.univ) (LinearMap.funLeft ℂ ℂ (v081207 N))
      (fun μ _ f h => (h.v081207 H N).v460018 trivial)
      (Submodule.sum_mem _ fun μ m => (w988544 H G hΓ (hf μ m)).v460018 trivial)) e
    generalize ∑ μ ∈ s, f μ = F at w136914 w
    have := v105279 (σ := v081207 (N : ℚ)⁻¹) (w942729 _) (w857241 w747348 w959335 G w841755 w fun T t T' t' s hs => by
      obtain ⟨δ, x, rfl⟩ := w841755.sep T t T' t' ⟨s, fun z => md'.ne T' t' (by rw [hs, z, zero_smul]), hs⟩
      obtain ⟨γ, u, y⟩ := w384715 δ x
      have w223984 := y _ (w942729 N T t)
      rw [w674330] at w223984
      have := w574703 γ (hΓ.1 γ u) (fun T t => by rw [y T t]; exact ((w841755.mem δ).1 x).2 _ (w942729 _ T t)) _ (w942729 N T t) s
        (by rw [w223984, w674330, hs])
      change F _ ^ e = _ * F _ ^ e
      rw [← w223984, w399631, w136914 γ u _ (w942729 N T t), mul_pow, ← pow_mul, mul_comm k, pow_mul, ← this, ← pow_mul]
      congr 2; ring)
    convert this using 1
    refine Set.ext fun T => and_congr_right fun t => ?_
    simp [w942729 _ T t, w399631, e0.ne']
  · rintro _ ⟨k, P, hP, -, rfl⟩
    have w := w508862 w734788 (d := 0) (w438585 w734788 (d := 0) (x := fun T => co M (v081207 (N : ℚ)⁻¹ T))
      (fun x => ((w157521 H w747348 G w841755 x).v081207 H _).v460018 (w644674 _ _)) hP) (2 * e)
    rw [mul_one, mul_assoc] at w
    obtain ⟨j, F, a, b, d⟩ := w023310 H G.w441847 hΓ.1 w379032 w734788 (d := 0) w fun γ m T t => by
      obtain ⟨s, -, hs⟩ : w478944 (co M (v081207 (N : ℚ)⁻¹ T)) (co M (v081207 (N : ℚ)⁻¹ (v089970 γ.1 T))) := m.2 T t
      have := w047994.w835049 hP (RingHom.id ℂ) s (co M (v081207 (N : ℚ)⁻¹ T))
      change eval _ P ^ _ = _ * eval _ P ^ _
      rw [pow_mul _ e, ← w574703 γ m.1 m.2 T t s hs, hs, ← pow_mul, mul_comm _ k, pow_mul s, ← mul_pow]
      exact congrArg (· ^ _) this
    obtain ⟨s, u, x, rfl⟩ := split H hΓ.1 a (fun μ h => h.1) b
    exact ⟨_, ⟨_, s, u, fun μ m => (x μ m).2.1.v489398 H w085608.w519032 G.w441847 (x μ m).1 (x μ m).2.2, rfl⟩,
      fun T t => (d T t).trans (by simp [e0.ne'])⟩
  · rintro _ ⟨𝔥, T, a, rfl⟩
    exact ⟨fun _ h => h.1, fun γ m => let ⟨w643958, x, y⟩ := w132677 H w085608.w888149 w399601 (hΓ.1 γ m) a; ⟨w643958, _, x, y⟩⟩
  · rintro ⟨𝔥, ⟨T, t⟩, rfl⟩
    obtain ⟨-, -, x, -, y, -⟩ := (w743280 g r).2.2 T t.1
    obtain ⟨w643958, a, b⟩ := y 𝔥 t
    exact ⟨_, ⟨w643958, T, a, rfl⟩, by rw [(x w643958 a).2, b]⟩
  · rintro ⟨_, ⟨𝔥, T, a, rfl⟩, rfl⟩
    have := (((w743280 g r).2.2 T a.1).2.2.1 𝔥 a).2
    exact ⟨𝔥, ⟨T, this ▸ ⟨a.1, by rw [sub_self]; exact zero_mem _⟩⟩, by rw [this]⟩

end w228282.v542856
