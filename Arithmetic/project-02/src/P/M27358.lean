import P.M15797
import P.M45558

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w541206.v228379

open v476208 w419262 w493200 w578785

variable {L : Type} [Field L] {g : ℕ}

private theorem w409726 {S T : Type} [CommRing S] [CommRing T] [Algebra S T] (A : Subalgebra S T)
    {y z : T} (hy : y ∈ A) (hz : z ∈ A) (Q : MvPolynomial (Fin 2) S) : MvPolynomial.aeval ![y, z] Q ∈ A := by
  have h : MvPolynomial.aeval ![y, z] Q ∈ Algebra.adjoin S (Set.range ![y, z]) := by
    rw [← MvPolynomial.aeval_range]
    exact ⟨Q, rfl⟩
  refine Algebra.adjoin_le ?_ h
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hy
  · exact hz

private theorem w726716 {T : Type} [CommRing T] [Algebra L T] (A : Subalgebra L T)
    (χ : A →ₐ[L] L) {y z : T} (hy : y ∈ A) (hz : z ∈ A) (Q : MvPolynomial (Fin 2) L) :
    χ ⟨MvPolynomial.aeval ![y, z] Q, w409726 A hy hz Q⟩ =
      MvPolynomial.eval ![χ ⟨y, hy⟩, χ ⟨z, hz⟩] Q := by
  have h1 : (⟨MvPolynomial.aeval ![y, z] Q, w409726 A hy hz Q⟩ : A) =
      MvPolynomial.aeval ![(⟨y, hy⟩ : A), ⟨z, hz⟩] Q := by
    apply Subtype.ext
    change MvPolynomial.aeval ![y, z] Q = A.val (MvPolynomial.aeval ![(⟨y, hy⟩ : A), ⟨z, hz⟩] Q)
    have w573381 : (fun i => A.val (![(⟨y, hy⟩ : A), ⟨z, hz⟩] i)) = ![y, z] := by
      funext i
      fin_cases i <;> rfl
    rw [MvPolynomial.comp_aeval_apply, w573381]
  have w573381 : (fun i => χ (![(⟨y, hy⟩ : A), ⟨z, hz⟩] i)) = ![χ ⟨y, hy⟩, χ ⟨z, hz⟩] := by
    funext i
    fin_cases i <;> rfl
  rw [h1, MvPolynomial.comp_aeval_apply, w573381]
  rfl

private theorem w339672 {R : Type} [CommRing R] (C : w569116 R g) (j : ℕ) : C.f j ∈ C.ring :=
  Algebra.subset_adjoin ⟨j, rfl⟩

private theorem w052395 {R : Type} [CommRing R] (C : w569116 R g) {a : ℕ} (b : Fin a → R) : C.v688623 b ∈ C.ring :=
  C.ring.add_mem (w339672 C _) (C.ring.sum_mem fun _ _ => w806388 _ _ (w339672 C _))

private theorem w551201 {R : Type} [CommRing R] {C : w569116 R g} (hC : C.v225906) {a : ℕ} (ha : 2 * g ≤ a)
    (b : Fin a → R) : w371391 a (C.v688623 b) := by
  have key : ∀ n ≤ -(a : ℤ), (∑ h, b h • C.f h).coeff n = 0 := by
    intro n hn
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun h _ => ?_
    obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = -(l : ℤ) := ⟨(-n).toNat, by omega⟩
    have := h.2
    rw [HahnSeries.coeff_smul, w882896.w118323 hC (w882896.w085664 hC (by omega))]
    split_ifs with h'
    · omega
    · rw [smul_zero]
  have hf := w882896.w887295 hC ha
  refine ⟨?_, fun n hn => ?_⟩
  · rw [w569116.v688623, HahnSeries.coeff_add, hf.1, key _ le_rfl, add_zero]
  · rw [w569116.v688623, HahnSeries.coeff_add, hf.2 n hn, key _ hn.le, add_zero]

private theorem w021492 (C : w569116 L g) {a : ℕ} (b : Fin a → L) :
    (⟨C.v688623 b, w052395 C b⟩ : C.ring) = w247385 C a + ∑ j, b j • w247385 C j := by
  apply Subtype.ext
  simp only [w569116.v688623, w247385, Subalgebra.coe_add]
  congr 1
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [w541206.w075639]
  exact (Algebra.smul_def _ _).symm

private theorem w594154 {R : Type} [CommRing R] {a b : ℕ} {y z : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (h : w707149 a b y z F) : w331596 a b y z F :=
  ⟨h.2, fun i j => by rw [h.1, HahnSeries.coeff_zero]⟩

private theorem w111058 (hS : v754175) (w611545 : w411010) {C : w569116 L g} (hC : C.v225906)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) {y z : L⸨X⸩} (hy : w371391 a y) (hz : w371391 b z)
    (w567796 : y ∈ C.ring) (hzC : z ∈ C.ring) {F : MvPolynomial (Fin 2) L} (hF : w331596 a b y z F) :
    w707149 a b y z F := by
  obtain ⟨G, hG⟩ := (hS.relation L a b y z ha hb hab hy hz).2.2.2 g C inferInstance hC w567796 hzC
  rwa [(w611545 L a b y z ha hb hab hy hz).1.unique hF (w594154 hG)]

private theorem w579125 {R : Type} [CommRing R] {P q r : ℕ} {w y f : R⸨X⸩}
    (hw : ∀ n < -(P : ℤ), w.coeff n = 0) (hy : w371391 q y) (hf : w371391 r f) (hP : P < q + r) :
    w371391 (q + r) (w + y * f) := by
  have hm := w882896.w558704 hy hf
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_add, hm.1, hw _ (by push_cast; omega), zero_add]
  · rw [HahnSeries.coeff_add, hm.2 n hn, hw _ (by omega), zero_add]

private theorem v049468 [IsAlgClosed L] (hSR : w157996) {C : w569116 L g} (hC : C.v225906)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) {y z : C.ring} (hy : w371391 a y.1)
    (hz : w371391 b z.1) {F : MvPolynomial (Fin 2) L} (hF : w707149 a b y.1 z.1 F) (χ : C.ring →ₐ[L] L)
    (h : MvPolynomial.eval ![χ y, χ z] (MvPolynomial.pderiv 1 F) ≠ 0) :
    ∃ y₀ ∈ RingHom.ker χ, RingHom.ker χ ≤ Ideal.span {y₀} ⊔ RingHom.ker χ ^ 2 :=
  ⟨_, by simp [RingHom.mem_ker], (((hSR L g a b C y z F hC ha hb hab hy hz hF).2 χ).1 h).2⟩

private theorem w522624 {C : w569116 L g} (χ : C.ring →ₐ[L] L) {y₀ : C.ring} (hy₀ : y₀ ∈ RingHom.ker χ)
    (w441061 : RingHom.ker χ ≤ Ideal.span {y₀} ⊔ RingHom.ker χ ^ 2) (c : ℕ → L)
    (hc : ∀ j, w247385 C j - algebraMap L C.ring (χ (w247385 C j)) - algebraMap L C.ring (c j) * y₀ ∈
      RingHom.ker χ ^ 2)
    {a : ℕ} (τ : Fin a → L) (hk : c a + ∑ j : Fin a, c j * τ j ≠ 0) :
    RingHom.ker χ ≤ Ideal.span {(w247385 C a + ∑ j, τ j • w247385 C j) -
      algebraMap L C.ring (χ (w247385 C a + ∑ j, τ j • w247385 C j))} ⊔ RingHom.ker χ ^ 2 := by
  refine w151107 χ hy₀ w441061 hk ?_
  set e : ℕ → C.ring := fun j => w247385 C j - algebraMap L C.ring (χ (w247385 C j)) with he
  have hs : ∑ j : Fin a, algebraMap L C.ring (τ j) * (e j - algebraMap L C.ring (c j) * y₀) =
      ∑ j : Fin a, τ j • w247385 C j - algebraMap L C.ring (∑ j : Fin a, τ j * χ (w247385 C j)) -
        algebraMap L C.ring (∑ j : Fin a, c j * τ j) * y₀ := by
    rw [map_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [he, Algebra.smul_def, map_mul]
    ring
  have w573381 : χ (w247385 C a + ∑ j, τ j • w247385 C j) =
      χ (w247385 C a) + ∑ j : Fin a, τ j * χ (w247385 C j) := by
    simp [map_sum]
  have key : (w247385 C a + ∑ j, τ j • w247385 C j) -
      algebraMap L C.ring (χ (w247385 C a + ∑ j, τ j • w247385 C j)) -
        algebraMap L C.ring (c a + ∑ j : Fin a, c j * τ j) * y₀ =
      (e a - algebraMap L C.ring (c a) * y₀) +
        ∑ j : Fin a, algebraMap L C.ring (τ j) * (e j - algebraMap L C.ring (c j) * y₀) := by
    rw [hs, w573381]
    simp only [he, map_add]
    ring
  rw [key]
  exact Ideal.add_mem _ (hc _) (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hc j))

private theorem w733828 (hg : 0 < g) :
    4 * g ^ 2 - 1 = (2 * g - 1) * (2 * g + 1) ∧ 0 < 4 * g ^ 2 - 1 ∧ 2 * g ≤ 12 * (4 * g ^ 2 - 1) + 1 ∧
    (4 * g + 2 - 1) * (4 * g + 3) < 4 * g ^ 2 - 1 + (12 * (4 * g ^ 2 - 1) + 1) ∧
    4 * g ^ 2 - 1 + (12 * (4 * g ^ 2 - 1) + 1) = 13 * (4 * g ^ 2 - 1) + 1 ∧
    (4 * g ^ 2 - 1) * (4 * g + 2) ≤ (4 * g + 2) ^ 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  have hM : 4 * (k + 1) ^ 2 - 1 = 4 * k ^ 2 + 8 * k + 3 := Nat.sub_eq_of_eq_add (by ring)
  rw [hM, show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 4 * (k + 1) + 2 - 1 = 4 * k + 5 by omega]
  refine ⟨by ring, by omega, by nlinarith, by nlinarith, by ring, ?_⟩
  calc (4 * k ^ 2 + 8 * k + 3) * (4 * (k + 1) + 2) ≤ (4 * (k + 1) + 2) ^ 3 * (4 * (k + 1) + 2) :=
        Nat.mul_le_mul_right _ (by nlinarith)
    _ = (4 * (k + 1) + 2) ^ 4 := by ring

theorem w286272 : w334591 := by
  intro w784026 w611545 L _ _ g C t hg w740289 ht hC
  classical
  have hS := w784026.w930249
  have hSR := w784026.w925191
  obtain ⟨h1, h2, h3⟩ := (w784026.w279647 g).1 L C hC
  obtain ⟨w775561, w646646, hK, hlt, hsum, hMN⟩ := w733828 hg
  set M := 4 * g ^ 2 - 1 with w357003
  set K := 12 * M + 1 with w423438
  set N := (4 * g + 2) ^ 4 with w902749
  have w713276 : ∀ k : ℕ, 0 < k → k ≤ N → (k : L) ≠ 0 := by
    intro k hk w844260 h0
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hk w844260
    apply w740289
    rw [small, hc, Nat.cast_mul, h0, zero_mul]
  have w188591 : ∀ i j : Fin (N + 1), ((i : ℕ) : L) = ((j : ℕ) : L) → i = j := by
    have key : ∀ i j : Fin (N + 1), (i : ℕ) < j → ((i : ℕ) : L) ≠ ((j : ℕ) : L) := by
      intro i j hij heq
      apply w713276 (j - i) (by omega) (by omega)
      rw [Nat.cast_sub hij.le, heq, sub_self]
    intro i j hij
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact absurd hij (key i j h)
    · exact Fin.ext h
    · exact absurd hij.symm (key j i h)
  have w863424 : 4 * g + 2 ≤ N := Nat.le_self_pow (by norm_num) _
  have w495075 : M ≤ N := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hMN
  have hu2 : IsUnit ((4 * g + 2 : ℕ) : L) := (w713276 _ (by omega) w863424).isUnit
  have w892245 : (2 * g).Coprime (2 * g + 1) := by simp
  have w947363 : (4 * g + 2).Coprime (4 * g + 3) := by
    rw [show 4 * g + 3 = 4 * g + 2 + 1 by ring]
    simp
  have w718337 : M.Coprime (13 * M + 1) := by simp
  have w722820 : w371391 (2 * g) (C.f (2 * g)) := w882896.w887295 hC le_rfl
  have w081952 : w371391 (2 * g + 1) (C.f (2 * g + 1)) := w882896.w887295 hC (by omega)
  have hfK : w371391 K (C.f K) := w882896.w887295 hC hK
  have w508645 : ∀ F₁, w331596 (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) F₁ →
      w371391 M (t • MvPolynomial.aeval ![C.f (2 * g), C.f (2 * g + 1)] (MvPolynomial.pderiv 1 F₁)) := by
    intro F₁ hF₁
    rw [w775561]
    exact ((w611545 L _ _ _ _ (by omega) (by omega) w892245 w722820 w081952).2 F₁ hF₁).2.1 t ht
  have w917482 : ∀ (b : Fin (4 * g + 2) → L) (b' : Fin (4 * g + 3) → L) (F₂ : MvPolynomial (Fin 2) L)
      (y : L⸨X⸩), w707149 (4 * g + 2) (4 * g + 3) (C.v688623 b) (C.v688623 b') F₂ → w371391 M y →
      w371391 (13 * M + 1) (MvPolynomial.aeval ![C.v688623 b, C.v688623 b'] (MvPolynomial.pderiv 1 F₂) + y * C.f K) := by
    intro b b' F₂ y hF₂ hy
    have hm := w148011 (by omega) hu2 (w551201 hC (by omega) b)
      (w551201 hC (by omega) b') hF₂
    rw [← hsum]
    refine w579125 (fun n hn => ?_) hy hfK hlt
    have h0 := hm.2 n hn
    rw [HahnSeries.coeff_smul, smul_eq_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (Units.ne_zero _)
  constructor
  swap
  · rintro ⟨b, b', d, -, -, ⟨F₁, F₂, F₃, y, hF₁, hF₂, hy, w176862, w418463⟩, hd⟩
    have w594193 := w551201 hC (by omega : 2 * g ≤ 4 * g + 2) fun h => ((b h : ℕ) : L)
    have hZ2 := w551201 hC (by omega : 2 * g ≤ 4 * g + 3) fun h => ((b' h : ℕ) : L)
    have hR₁ := w111058 hS w611545 hC (by omega) (by omega) w892245 w722820 w081952 (w339672 C _) (w339672 C _) hF₁
    have hR₂ := w111058 hS w611545 hC (by omega) (by omega) w947363 w594193 hZ2 (w052395 C _)
      (w052395 C _) hF₂
    have hP1 := w409726 C.ring (w339672 C (2 * g)) (w339672 C (2 * g + 1)) (MvPolynomial.pderiv 1 F₁)
    have hW := w409726 C.ring (w052395 C fun h => ((b h : ℕ) : L)) (w052395 C fun h => ((b' h : ℕ) : L))
      (MvPolynomial.pderiv 1 F₂)
    have w567796 : y ∈ C.ring := hy ▸ w806388 _ t hP1
    have w895458 : w371391 M y := hy ▸ w508645 F₁ hF₁
    have w172296 := w917482 _ _ F₂ y hR₂ w895458
    have hzC := C.ring.add_mem hW (C.ring.mul_mem w567796 (w339672 C K))
    have w791105 := w111058 hS w611545 hC w646646 (by omega) w718337 w895458 w172296 w567796 hzC w176862
    have w828915 := hSR L g M (13 * M + 1) C ⟨y, w567796⟩ ⟨_, hzC⟩ F₃ hC w646646 (by omega) w718337 w895458 w172296 w791105
    refine h1.2 fun χ => ?_
    by_cases w221749 : χ ⟨y, w567796⟩ = 0
    · refine v049468 hSR hC (by omega) (by omega) w947363 (y := ⟨_, w052395 C _⟩)
        (z := ⟨_, w052395 C _⟩) w594193 hZ2 hR₂ χ ?_
      rw [← w726716 C.ring χ (w052395 C _) (w052395 C _)]
      intro h0
      apply hd
      rw [w418463]
      refine w828915.1.2 ⟨χ, w221749, ?_⟩
      have : (⟨_, hzC⟩ : C.ring) = ⟨_, hW⟩ + ⟨y, w567796⟩ * ⟨C.f K, w339672 C K⟩ := rfl
      rw [this, map_add, map_mul, h0, w221749, zero_mul, add_zero]
    · refine v049468 hSR hC (by omega) (by omega) w892245 (y := ⟨_, w339672 C _⟩)
        (z := ⟨_, w339672 C _⟩) w722820 w081952 hR₁ χ ?_
      rw [← w726716 C.ring χ (w339672 C _) (w339672 C _)]
      intro h0
      apply w221749
      have : (⟨y, w567796⟩ : C.ring) = algebraMap L C.ring t * ⟨_, hP1⟩ :=
        Subtype.ext (by
          change y = ((algebraMap L C.ring t * ⟨_, hP1⟩ : C.ring) : L⸨X⸩)
          rw [hy, w541206.w075639]
          rfl)
      rw [this, map_mul, AlgHom.commutes, h0, mul_zero]
  · intro w140992
    obtain ⟨F₁, hR₁⟩ := (hS.relation L _ _ _ _ (by omega) (by omega) w892245 w722820 w081952).2.2.2 g C inferInstance hC
      (w339672 C _) (w339672 C _)
    have hP1 := w409726 C.ring (w339672 C (2 * g)) (w339672 C (2 * g + 1)) (MvPolynomial.pderiv 1 F₁)
    set yr : C.ring := ⟨_, w806388 _ t hP1⟩ with hyr
    have w895458 : w371391 M yr.1 := w508645 F₁ (w594154 hR₁)
    obtain ⟨hy1, hy2⟩ := w068392 w895458
    have hQ := h3 M yr (fun h => hy1 (congrArg Subtype.val h)) hy2
    have w049830 : {χ : C.ring →ₐ[L] L | χ yr = 0}.Finite := Set.finite_of_encard_le_coe hQ
    set Z := w049830.toFinset with w508491
    have hZc : Z.card ≤ M := by
      rw [w049830.encard_eq_coe_toFinset_card] at hQ
      exact_mod_cast hQ
    choose y₀ hy₀ w441061 using h1.1 w140992
    have he : ∀ (χ : C.ring →ₐ[L] L) j,
        w247385 C j - algebraMap L C.ring (χ (w247385 C j)) ∈ RingHom.ker χ := fun χ j => by
      simp [RingHom.mem_ker]
    choose c hc using fun χ j => w250352 χ (hy₀ χ) (w441061 χ) (he χ j)
    have hc0 : ∀ χ, ∃ j ≤ 4 * g + 1, c χ j ≠ 0 := by
      intro χ
      by_contra! w264725
      apply h2 χ
      refine (w340594 hC χ).trans ?_
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      have := hc χ j
      rw [w264725 j (by omega), map_zero, zero_mul, sub_zero] at this
      exact this
    obtain ⟨τ, hτ⟩ := w421151 w188591 Z (hZc.trans w495075) (fun χ => c χ (4 * g + 2))
      (fun χ (j : Fin (4 * g + 2)) => c χ j) (fun χ _ => Or.inr fun w573381 => by
        obtain ⟨j, hj, hcj⟩ := hc0 χ
        exact hcj (congrFun w573381 ⟨j, by omega⟩))
    set bL : Fin (4 * g + 2) → L := fun h => ((τ h : ℕ) : L) with hbL
    set w825200 : C.ring := ⟨C.v688623 bL, w052395 C bL⟩ with w211774
    have w798073 : w825200 = w247385 C (4 * g + 2) + ∑ j, bL j • w247385 C j := w021492 C bL
    have hgen : ∀ χ ∈ Z, RingHom.ker χ ≤ Ideal.span {w825200 - algebraMap L C.ring (χ w825200)} ⊔ RingHom.ker χ ^ 2 := by
      intro χ hχ
      rw [w798073]
      exact w522624 χ (hy₀ χ) (w441061 χ) (c χ) (hc χ) bL (hτ χ hχ)
    have w746549 : w371391 (4 * g + 2) w825200.1 := w551201 hC (by omega) bL
    have w423081 : ∀ χ : C.ring →ₐ[L] L, ∃ T : Finset (C.ring →ₐ[L] L), T.card ≤ 4 * g + 2 ∧
        ∀ χ' : C.ring →ₐ[L] L, χ' w825200 = χ w825200 → χ' ∈ T := by
      intro χ
      obtain ⟨hw1, w503105⟩ := w068392 (w341822 (by omega) w746549 (χ w825200))
      have hQ' := h3 (4 * g + 2) (w825200 - algebraMap L C.ring (χ w825200)) (fun h => hw1 (congrArg Subtype.val h)) w503105
      have hfin := Set.finite_of_encard_le_coe hQ'
      refine ⟨hfin.toFinset, ?_, fun χ' h => ?_⟩
      · rw [hfin.encard_eq_coe_toFinset_card] at hQ'
        exact_mod_cast hQ'
      · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, map_sub, AlgHom.commutes, h]
        simp
    choose T w236722 hT using w423081
    set P := Z.biUnion fun χ => ((T χ).erase χ).image fun χ' => (χ, χ') with w799076
    have hPc : P.card ≤ N := by
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_sum fun χ _ => Finset.card_image_le.trans
        (Finset.card_erase_le.trans (w236722 χ))).trans ?_
      rw [Finset.sum_const, smul_eq_mul]
      exact (Nat.mul_le_mul_right _ hZc).trans hMN
    obtain ⟨τ', hτ'⟩ := w421151 w188591 P hPc
      (fun p => p.2 (w247385 C (4 * g + 3)) - p.1 (w247385 C (4 * g + 3)))
      (fun p (j : Fin (4 * g + 3)) => p.2 (w247385 C j) - p.1 (w247385 C j)) (fun p hp => Or.inr fun w573381 => by
        obtain ⟨χ, -, hp'⟩ := Finset.mem_biUnion.1 hp
        obtain ⟨χ', hχ', rfl⟩ := Finset.mem_image.1 hp'
        apply (Finset.mem_erase.1 hχ').1
        apply w761566 hC
        intro j hj
        have := congrFun w573381 ⟨j, by omega⟩
        simpa [sub_eq_zero] using this)
    set w385189 : Fin (4 * g + 3) → L := fun h => ((τ' h : ℕ) : L) with w226273
    set w671505 : C.ring := ⟨C.v688623 w385189, w052395 C w385189⟩ with w193936
    have w990526 : w371391 (4 * g + 3) w671505.1 := w551201 hC (by omega) w385189
    have w492754 : ∀ ψ : C.ring →ₐ[L] L,
        ψ w671505 = ψ (w247385 C (4 * g + 3)) + ∑ j : Fin (4 * g + 3), ψ (w247385 C j) * w385189 j := by
      intro ψ
      have w374277 : w671505 = w247385 C (4 * g + 3) + ∑ j, w385189 j • w247385 C j := w021492 C w385189
      rw [w374277, map_add, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hsep : ∀ χ ∈ Z, ∀ χ' : C.ring →ₐ[L] L, χ' w825200 = χ w825200 → χ' w671505 = χ w671505 → χ' = χ := by
      intro χ hχ χ' hy' hz'
      by_contra hne'
      have hp : (χ, χ') ∈ P := Finset.mem_biUnion.2
        ⟨χ, hχ, Finset.mem_image.2 ⟨χ', Finset.mem_erase.2 ⟨hne', hT χ χ' hy'⟩, rfl⟩⟩
      apply hτ' _ hp
      rw [w492754, w492754] at hz'
      have hs : ∑ j : Fin (4 * g + 3), (χ' (w247385 C j) - χ (w247385 C j)) * w385189 j =
          ∑ j : Fin (4 * g + 3), χ' (w247385 C j) * w385189 j - ∑ j : Fin (4 * g + 3), χ (w247385 C j) * w385189 j := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => sub_mul _ _ _
      rw [hs]
      linear_combination hz'
    obtain ⟨F₂, hR₂⟩ := (hS.relation L _ _ _ _ (by omega) (by omega) w947363 w746549 w990526).2.2.2 g C inferInstance hC
      w825200.2 w671505.2
    have hW := w409726 C.ring w825200.2 w671505.2 (MvPolynomial.pderiv 1 F₂)
    have w172296 := w917482 bL w385189 F₂ yr.1 hR₂ w895458
    have hzC := C.ring.add_mem hW (C.ring.mul_mem yr.2 (w339672 C K))
    obtain ⟨F₃, w791105⟩ := (hS.relation L _ _ _ _ w646646 (by omega) w718337 w895458 w172296).2.2.2 g C inferInstance hC yr.2 hzC
    have w828915 := hSR L g M (13 * M + 1) C yr ⟨_, hzC⟩ F₃ hC w646646 (by omega) w718337 w895458 w172296 w791105
    refine ⟨fun h => (τ h : ℕ), fun h => (τ' h : ℕ), F₃.coeff 0, fun h => (τ h).is_le, fun h => (τ' h).is_le,
      ⟨F₁, F₂, F₃, yr.1, w594154 hR₁, w594154 hR₂, rfl,
        w594154 w791105, rfl⟩, ?_⟩
    intro h0
    obtain ⟨χ, w221749, w887429⟩ := w828915.1.1 h0
    have w592917 : χ ∈ Z := by
      rw [w508491, Set.Finite.mem_toFinset]
      exact w221749
    have w905732 : χ ⟨_, hW⟩ = 0 := by
      have : (⟨_, hzC⟩ : C.ring) = ⟨_, hW⟩ + yr * ⟨C.f K, w339672 C K⟩ := rfl
      rw [this, map_add, map_mul, w221749, zero_mul, add_zero] at w887429
      exact w887429
    have w000881 : χ ⟨_, hW⟩ = MvPolynomial.eval ![χ w825200, χ w671505] (MvPolynomial.pderiv 1 F₂) :=
      w726716 C.ring χ w825200.2 w671505.2 _
    rw [w000881] at w905732
    exact ((hSR L g _ _ C w825200 w671505 F₂ hC (by omega) (by omega) w947363 w746549 w990526 hR₂).2 χ).2
      ⟨hsep χ w592917, hgen χ w592917⟩ w905732

end w439130.w705092.w541206.v228379
