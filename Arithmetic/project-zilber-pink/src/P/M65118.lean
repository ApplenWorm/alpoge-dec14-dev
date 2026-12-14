import P.M55655
set_option autoImplicit false
noncomputable section
namespace w810138.w527224.G
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem w134771 {𝔩 : Lie g} (f : v460876 g ℝ →ₗ[ℝ] v460876 g ℝ) (U : Submodule ℝ (v460876 g ℝ)) (h : ∀ A ∈ 𝔩, f (toR A) ∈ U) :
    ∀ Y ∈ w398963 𝔩, f Y ∈ U := fun _ hy =>
  (Submodule.span_le (p := U.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
theorem w480038 {𝔩 : Lie g} {x : v460876 g ℝ} {U : Submodule ℝ (v460876 g ℝ)} (h : ∀ A ∈ 𝔩, x * toR A - toR A * x ∈ U) :
    ∀ Y ∈ w398963 𝔩, x * Y - Y * x ∈ U := w134771 (LinearMap.mulLeft ℝ x - LinearMap.mulRight ℝ x) U h
theorem w749201 {α : w467740 g} {𝔩 w431854 : Lie g} (h : ∀ A ∈ 𝔩, w919917 ℚ α A ∈ w431854) : ∀ Y ∈ w398963 𝔩, w919917 ℝ α Y ∈ w398963 w431854 :=
  w134771 (LinearMap.mulRight ℝ (w154094 ℝ α⁻¹) ∘ₗ LinearMap.mulLeft ℝ (w154094 ℝ α)) _ fun A hA => by
    have := w646576 (h A hA)
    have e : ∀ β : w467740 g, toR (w154094 ℚ β) = w154094 ℝ β := fun β => w351777 β.1
    rwa [w919917, w229953, w229953, e, e] at this
theorem w133299 {R : Type} [CommRing R] {x y : v460876 g R} (h : w238469 x) (k : w238469 y) : w238469 (x * y - y * x) := by
  simp only [w238469, transpose_sub, transpose_mul] at h k ⊢
  linear_combination (norm := noncomm_ring) yᵀ * h - k * x - xᵀ * k + h * y
theorem v511422 {𝔫 K : Lie g} {x : v460876 g ℚ}
    (pf : ∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A})
    (h : ∀ a ∈ 𝔫, x * a - a * x ∈ K.normalizer) (le : 𝔫 ≤ K) : ∀ y ∈ 𝔫, x * y - y * x ∈ K := fun y hy =>
  (Submodule.span_le (p := K.toSubmodule.comap (LinearMap.mulLeft ℚ x - LinearMap.mulRight ℚ x))).2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have := sub_mem ((LieSubalgebra.mem_normalizer_iff _ _).1 (h a ha) b (le hb))
      ((LieSubalgebra.mem_normalizer_iff _ _).1 (h b hb) a (le ha))
    change x * _ - _ * x ∈ K
    convert this using 1
    simp only [Ring.lie_def]; noncomm_ring) (pf y hy)

theorem v537254 (l1 : v804937) (w079641 : v972529) (w166225 : w556393) (w285968 : w129794) (w599009 : w997614) {G : Type} [Group G] {ρ : Bool → G →* w467740 g} {𝒯}
    (F : w889322 ρ 𝒯) (𝔪 : Lie g) {s} (hs : s ∈ 𝒯) (hm : w040329 (s false) ∈ w398963 𝔪) : ∃ 𝔫 : Lie g,
    (∀ Y, Y ∈ w398963 𝔫 ↔ w238469 Y ∧ ∀ γ, w919917 ℝ (ρ false γ) Y ∈ w398963 𝔪) ∧ ∀ t ∈ 𝒯, w496948 𝔫 (t false) := by
  have ex : ∀ γ, ∃ 𝔩 : Lie g, ∀ Y, Y ∈ w398963 𝔩 ↔ w919917 ℝ (ρ false γ) Y ∈ w398963 𝔪 := fun γ => by
    obtain ⟨𝔩, h⟩ := (w599009 g _ ((w079641 g).2.1 (ρ false γ)⁻¹).1).1 𝔪
    refine ⟨𝔩, fun Y => ⟨w749201 (fun A hA => (w998303 h _).2 (by rwa [w195912])) Y, fun hY => ?_⟩⟩
    have := w749201 (fun A hA => (w998303 h A).1 hA) _ hY
    rwa [w195912] at this
  choose f hf using ex
  obtain ⟨𝔰, s1, s2⟩ := (w285968 g).2.1
  have mem : ∀ Y, Y ∈ w398963 (sInf (insert 𝔰 (Set.range f))) ↔ w238469 Y ∧ ∀ γ, w919917 ℝ (ρ false γ) Y ∈ w398963 𝔪 := fun Y => by
    rw [(w285968 g).1]
    simp only [Submodule.mem_iInf, Set.forall_mem_insert, Set.forall_mem_range, s2, hf]
  refine ⟨_, mem, fun t ht => ⟨F.mem t ht _, fun A hA => (s1 A).1 ((SetLike.le_def.1 (sInf_le (Set.mem_insert _ _))) hA), fun A hA => ?_⟩⟩
  generalize sInf (insert 𝔰 (Set.range f)) = 𝔫 at *
  obtain ⟨Z, w617143, w020316⟩ := F.split false
  have st : ∀ γ, ∀ x ∈ w398963 𝔫, w919917 ℝ (ρ false γ) x ∈ w398963 𝔫 := fun γ x hx =>
    (mem _).2 ⟨w929157 _ _ ((mem x).1 hx).1, fun δ => by rw [← w238173, ← map_mul]; exact ((mem x).1 hx).2 _⟩
  have le : ∀ x ∈ w398963 𝔫, x ∈ w398963 𝔪 := fun x hx => by
    have := ((mem x).1 hx).2 1
    rwa [map_one, w903492] at this
  have e : ∀ x, Z * x - x * Z = (w040329 (s false) * x - x * w040329 (s false)) -
      ((w040329 (s false) - Z) * x - x * (w040329 (s false) - Z)) := fun x => by noncomm_ring
  have hx := w646576 hA
  have w512847 : Z * toR A - toR A * Z ∈ w398963 𝔫 := (mem _).2 ⟨by
    rw [e]
    exact w253527 (w133299 ((l1 g).1 _ (F.mem s hs _)).2.1 ((mem _).1 hx).1) ((mem _).1 (w020316 _ st s hs _ hx)).1,
    fun γ => by
    rw [w560700, w501556, w501556, w617143, e]
    exact sub_mem (((w166225 g).2.2 𝔪).2.2.1 _ hm _ (le _ (st γ _ hx))) (le _ (w020316 _ st s hs _ (st γ _ hx)))⟩
  convert add_mem w512847 (w020316 _ st t ht _ hx) using 1
  noncomm_ring

theorem w220592 (l1 : v804937) (w079641 : v972529) (w166225 : w556393) (w285968 : w129794) (w497427 : w973823) (w485162 : w814132) (w811016 : w753698) (w599009 : w997614) (w001567 : w660895) :
    w793860 := fun g => by
  obtain ⟨c, w001567⟩ := w001567 g
  refine ⟨c, fun G _ ρ 𝒯 𝔥 w643958 N F s hs τ hτ ha ⟨x, x1, w838305, w862646⟩ ha' hd hn => ?_⟩
  obtain ⟨𝔫, mem, w831843⟩ := v537254 l1 w079641 w166225 w285968 w599009 F 𝔥.normalizer hs (w627527 𝔥.le_normalizer ha.1.2.2)
  obtain ⟨𝔨, w456038, w475049, w303567, w824431⟩ := (w485162 g 𝔫 _).1 (w831843 s hs)
  have pf := ((w485162 g 𝔨 _).2 w475049).2.1
  have w513829 := ((l1 g).1 _ hn.1).1
  have w464246 : ∀ Y, Y ∈ v034485 (s false) ↔ w040329 (s false) * Y + Y * w040329 (s false) = 0 := fun Y => Iff.rfl
  have m1 : 𝔨 ≤ v804134 (s false) := w475049.2 _ fun Y ⟨w223984, y2⟩ => by
    have w501625 := ((mem Y).1 (w627527 w456038 w223984)).2 1
    rw [map_one, w903492] at w501625
    have w822701 := w480038 (((w285968 g).2.2.1 𝔥 Y).1 w501625) _ ha.1.2.2
    have w372155 := w480038 (x := w040329 (s false)) (U := w398963 (v804134 (s false))) (fun A hA => by
      have := w480038 (x := toR A) (U := w398963 (v804134 (s false))) (fun B hB => by
        have := w646576 (ha.2 A hA B hB)
        rwa [w461544, w229953, w229953] at this) _ ha.1.2.2
      simpa only [neg_sub] using neg_mem this) _ w822701
    have w556408 := (w464246 Y).1 y2
    refine ((w398963 (v804134 (s false))).smul_mem_iff (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
    rw [Nat.cast_smul_eq_nsmul]
    convert w372155 using 1
    linear_combination (norm := noncomm_ring) w513829 * Y + 3 * Y * w513829 - 2 * w556408 * w040329 (s false)
  obtain ⟨-, -, d1, d2, -⟩ := (w811016 g _).2.1 w643958 ha'.1
  have w066881 : 𝔨 ≤ w643958 := m1.trans (((w285968 g).2.2.2.2 _ hn.1).2 _ ((d2 _).1 ((d1 _).2 hn)).2.2)
  have w894543 : v804134 (τ false) ≤ 𝔫.normalizer :=
    ((w285968 g).2.2.2.2 _ ha'.1.1).2 _ (((w285968 g).2.2.1 𝔫 _).2 (w831843 τ hτ).2.2)
  obtain ⟨N', n1, w570428⟩ := w001567 w643958 𝔨 _ N hn w475049.1 w066881 (fun y hy => (LieSubalgebra.mem_normalizer_iff _ _).2
    (v511422 pf (fun a h => w824431 (v511422 pf (fun a h => w894543 (ha'.2 y hy a (w066881 h))) w456038 a h)) le_rfl)) pf hd
  refine ⟨𝔨, N', fun h0 => w862646 ?_, w475049, m1, w570428, by exact_mod_cast n1⟩
  have := (((w497427 g 𝔫 _ (w831843 s hs)).2.2.2.1 𝔨 w475049.1).1.1 w303567.symm.subset)
    ⟨w480038 (w831843 s hs).2.2 x ((mem x).2 ⟨x1, w838305⟩), (w464246 _).2 (by linear_combination (norm := noncomm_ring) w513829 * x - x * w513829)⟩
  have z := w134771 (𝔩 := 𝔨) LinearMap.id ⊥ (fun A hA => by
    rw [h0, LieSubalgebra.mem_bot] at hA
    rw [hA, Submodule.mem_bot]; ext; simp [toR]) _ this
  exact (sub_eq_zero.1 z).symm

theorem w138714 : w064036 := fun l1 w079641 w166225 w285968 _ w497427 w485162 w811016 w599009 w001567 => w220592 l1 w079641 w166225 w285968 w497427 w485162 w811016 w599009 w001567

end w810138.w527224.G
