import P.M29179

noncomputable section

namespace w439130.w165290

open Classical w439130.w469703 w439130.w057554 w439130.w559789
open Equiv

namespace w975660

theorem w591046 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : w553964 x ≤ w553964 y := by
  have hy : y ≠ 0 := fun hy => hx (le_antisymm (hy ▸ h) zero_le)
  unfold w553964
  rw [dif_neg hx, dif_neg hy]
  rw [← WithZero.coe_unzero hx, ← WithZero.coe_unzero hy, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem w901823 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : w875373 x = 0)
    (hy0 : w875373 y = 0) (h : w553964 x ≤ w553964 y) : x ≤ y := by
  unfold w553964 at h
  unfold w875373 at hx0 hy0
  rw [dif_neg hx, dif_neg hy] at h
  rw [dif_neg hx, neg_eq_zero] at hx0
  rw [dif_neg hy, neg_eq_zero] at hy0
  rw [← WithZero.coe_unzero hx, ← WithZero.coe_unzero hy, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by rw [hx0, hy0]⟩

theorem w874196 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (g : F) :
    S.w d g = 0 ↔ S.w579066 g = 0 := by
  rw [Valuation.zero_iff, Valuation.zero_iff]

theorem w008768 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.w d g ≤ S.w d h) : S.w579066 g ≤ S.w579066 h := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hh : h ≠ 0 := fun hh =>
    hgd (le_antisymm (by rw [hh, Valuation.map_zero] at hgh; exact hgh) zero_le)
  apply w901823 ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)
    (S.w342915 g) (S.w342915 h)
  rw [← S.size d g, ← S.size d h]
  exact w591046 hgd hgh

theorem w565748 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.w d g = S.w d h) : S.w579066 g = S.w579066 h :=
  le_antisymm (w008768 S d hgh.le) (w008768 S d hgh.ge)

namespace w217165

theorem w316361 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : w875373 x = 0)
    (hy0 : w875373 y = 0) (h : w553964 x = w553964 y) : x = y :=
  le_antisymm (w901823 hx hy hx0 hy0 h.le)
    (w901823 hy hx hy0 hx0 h.ge)

theorem w076096 : w176095 → w200138 → w608355 fun {_ _} _ _ _ {D} u {_} C =>
    ∀ y (d : (C.S y).Dir), w439130.w559789.w492462 D ((C.S y).w d) ((C.S y).δ d) u = w439130.w559789.w492462 D (C.S y).w579066 (C.S y).δ0 u ∧
      w439130.w559789.w492462 D (C.S y).w579066 (C.S y).δ0 u ≠ 0 := by
  intro G w297251 K F _ _ _ _ _ D u w050337 w552858 B hB C y d
  have h2K : (2 : K) ≠ 0 := two_ne_zero
  have w428092 : algebraMap K F 2 = 2 := map_ofNat _ 2
  have h2 : (2 : F) ≠ 0 := by
    rw [← w428092]; exact (map_ne_zero_iff _ (algebraMap K F).injective).2 h2K
  have w387345 : (C.S y).w579066 2 < 1 := by
    have := (C.S y).small
    simpa using this
  have w503105 : (C.S y).w d 2 = (C.S y).w579066 2 := by
    refine w316361 ((Valuation.ne_zero_iff _).2 h2) ((Valuation.ne_zero_iff _).2 h2)
      ?_ ((C.S y).w342915 2) ((C.S y).size d 2)
    have := (C.S y).const d 2
    rwa [w428092] at this
  have w114612 : (C.S y).w d 2 < 1 := w503105 ▸ w387345
  obtain ⟨t, hBt, -⟩ := C.w928708 y
  obtain ⟨q0, w190203⟩ := G.1.1.1 K F D u w050337 (C.S y).w579066 (C.S y).δ0 t w387345 (C.S y).w121116 hBt.1
  have w221876 := (G.1.2.1 K F D u w050337 (C.S y).w579066 (C.S y).δ0 q0 w387345 (C.S y).w121116 w190203).1
  have w528665 := (G.1.2.1 K F D u w050337 ((C.S y).w d) ((C.S y).δ d) (C.q y d) w114612 ((C.S y).ap d)
    (C.frob y d)).1
  have hlg := G.1.2.2.1 K F D u w050337 (C.S y) q0 (C.q y) ⟨t, hBt⟩ w190203 (C.frob y) d
  have hodd : w875373 (w439130.w559789.w492462 D ((C.S y).w d) ((C.S y).δ d) u) = 0 :=
    (w297251 K F D u w050337 w552858 B hB C).1.2 y |>.1 d
  have w389500 : w875373 (w439130.w559789.w492462 D (C.S y).w579066 (C.S y).δ0 u) = 0 := by
    obtain ⟨g, -, hg, -⟩ :=
      (G.2.2.2.2.2.2.2.2.2 K F D u w050337 (C.S y).w579066 (C.S y).w579066 (C.S y).δ0 q0).1 (fun _ _ => Iff.rfl)
    rw [hg]; exact (C.S y).w342915 g
  exact ⟨w316361 w528665 w221876 hodd w389500 hlg, w221876⟩

theorem w395015 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h : w439130.w559789.w897359 D u) (σ : Perm (Fin 4)) : w439130.w559789.w897359 D (u ∘ σ) where
  eq := by
    show ∑ i, u (σ i) = 0
    rw [Equiv.sum_comp σ u]
    exact h.eq
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (σ.injective.ne hij)
  w727026 := by
    obtain ⟨i, j, hij⟩ := h.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem w576051 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    w553964 (a * b) = w553964 a + w553964 b ∧ w875373 (a * b) = w875373 a + w875373 b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold w553964 w875373
  simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  constructor
  · rfl
  · rw [← neg_add]; rfl

theorem w175607 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) {t : F} (ht : w476491 S.w579066 t) : Nonempty S.Dir := by
  by_contra w713276
  rw [not_nonempty_iff] at w713276
  obtain ⟨c, hc⟩ := S.scale t
  have hc0 : algebraMap K F c ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero, Valuation.zero_iff] at hc
    exact ht.1 hc
  obtain ⟨c', hc'⟩ := S.regular (t / algebraMap K F c) (fun d => w713276.elim d)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-(c * c')) two_pos
  have h1 := ht.2.1 (algebraMap K F a) 1
  have h2 : algebraMap K F a ^ 2 + t * 1 ^ 2 =
      algebraMap K F c * (t / algebraMap K F c - algebraMap K F c') := by
    rw [← map_pow, ha, map_neg, map_mul]
    field_simp
    ring
  rw [h2, Valuation.map_mul, Valuation.map_one, one_pow, mul_one] at h1
  have w351557 : S.w579066 (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  have h3 : S.w579066 (algebraMap K F c) * S.w579066 (t / algebraMap K F c - algebraMap K F c') <
      S.w579066 (algebraMap K F c) := mul_lt_of_lt_one_right (zero_lt_iff.2 w351557) hc'
  rw [h1, ← hc] at h3
  exact lt_irrefl _ (lt_of_le_of_lt (le_max_right _ _) h3)

theorem w892010 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (a b : F) : v885041 w v (a + b) ≤ max (v885041 w v a) (v885041 w v b) := by
  have key : ∀ x y : F, w x ≤ w y → v885041 w v x ≤ v885041 w v y := by
    intro x y h
    unfold v885041
    have hr : ∀ e : F, (∏ i, v i) ^ 2 * e ^ 7 / v 0 = (∏ i, v i) ^ 2 / v 0 * e ^ 7 :=
      fun e => by ring
    rw [hr, hr, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left' h 7) _) 7
  rcases le_total (w a) (w b) with h | h
  · exact (key _ _ ((w.map_add a b).trans (max_le h le_rfl))).trans (le_max_right _ _)
  · exact (key _ _ ((w.map_add a b).trans (max_le le_rfl h))).trans (le_max_left _ _)

theorem w378688 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) {R : Γ} (hR : w875373 R = 0) (w221876 : R ≠ 0)
    {g h : F} (hgh : S.w d g ≤ S.w d h * R) : S.w579066 g ≤ S.w579066 h * R := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hh : h ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero, zero_mul] at hgh
    exact hgd (le_antisymm hgh zero_le)
  have w767044 : S.w579066 h ≠ 0 := (Valuation.ne_zero_iff _).2 hh
  have w061861 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).2 hh
  obtain ⟨l1, -⟩ := w576051 w061861 w221876
  obtain ⟨w702372, w012489⟩ := w576051 w767044 w221876
  apply w901823 ((Valuation.ne_zero_iff _).2 hg) (mul_ne_zero w767044 w221876) (S.w342915 g)
    (by rw [w012489, S.w342915 h, hR, add_zero])
  rw [w702372, ← S.size d g, ← S.size d h, ← l1]
  exact w591046 hgd hgh

theorem w415805 : w176095 → w200138 → w608355 fun {_ F} _ _ _ {D} u {_} C =>
    ∀ y, (∃ q0 : F → F, w702175 (C.S y).w579066 (C.S y).δ0 q0) ∧ ∀ q0 : F → F, w702175 (C.S y).w579066 (C.S y).δ0 q0 →
      w135607 D (C.S y).w579066 (C.S y).δ0 q0 u ∧ ∀ (σ : Perm (Fin 4)) E, w293445 D (C.S y).w579066 (C.S y).δ0 q0 (u ∘ σ) E →
        v885041 (C.S y).w579066 (u ∘ σ) E ≤ (C.S y).w579066 2 ^ 49 * w439130.w559789.w492462 D (C.S y).w579066 (C.S y).δ0 u := by
  intro hG hQ K F _ _ _ _ _ D u w871936 w552858 B hB C y
  obtain ⟨t, ht, -, -⟩ := C.w928708 y
  have w740289 : (C.S y).w579066 2 < 1 := by simpa using (C.S y).small
  refine ⟨hG.1.1.1 K F D u w871936 (C.S y).w579066 (C.S y).δ0 t w740289 (C.S y).w121116 ht.1, ?_⟩
  intro q0 w190203
  have w537430 : ∃ t, w198150 (C.S y) t := ⟨t, ht⟩
  obtain ⟨d⟩ := w175607 (C.S y) ht.1
  obtain ⟨w528665, w221876⟩ := w076096 hG hQ K F D u w871936 w552858 B hB C y d
  obtain ⟨w083031, w308868⟩ := hQ K F D u w871936 w552858 B hB C
  have w947021 : w875373 (w439130.w559789.w492462 D (C.S y).w579066 (C.S y).δ0 u) = 0 := by
    have h := (w083031.2 y).1 d
    unfold w439130.w559789.v739766 at h
    rwa [w528665] at h
  have w376289 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have w068834 : w875373 (1 : Γ) = 0 := by
    unfold w875373
    rw [dif_neg one_ne_zero]
    rfl
  have w682118 : (C.S y).w d 2 < 1 := by
    have w088828 : w875373 ((C.S y).w d 2) = 0 := by
      have h := (C.S y).const d 2
      rwa [map_ofNat] at h
    rw [← not_le]
    intro h1
    have h := w591046 one_ne_zero h1
    rw [(C.S y).size d 2] at h
    exact absurd (w901823 one_ne_zero ((Valuation.ne_zero_iff _).2 w376289) w068834
      ((C.S y).w342915 2) h) (not_le.2 w740289)
  have hsymm := hG.1.2.1 K F D u w871936 (C.S y).w579066 (C.S y).δ0 q0 w740289 (C.S y).w121116 w190203
  have hbound : ∀ (σ : Perm (Fin 4)) E, w293445 D (C.S y).w579066 (C.S y).δ0 q0 (u ∘ σ) E →
      v885041 (C.S y).w579066 (u ∘ σ) E ≤ (C.S y).w579066 2 ^ 49 * w439130.w559789.w492462 D (C.S y).w579066 (C.S y).δ0 u := by
    intro σ E hE
    obtain ⟨σ', E', hσ', w745764⟩ := (hG.1.2.2.2.1 K F D u w871936 ((C.S y).w d) ((C.S y).δ d) (C.q y d)
      w682118 ((C.S y).ap d) (C.frob y d)).1 (σ 0)
    have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
        w293445 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ c.1) c.2 := ⟨(σ', E'), hσ', w745764⟩
    have w867565 : w733006 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u (σ 0) =
        v885041 ((C.S y).w d) (u ∘ hex.choose.1) hex.choose.2 := by
      unfold w733006
      exact dif_pos hex
    have hc := hex.choose_spec
    generalize hex.choose = c at w867565 hc
    obtain ⟨hc0, w009678⟩ := hc
    have hτ : (σ⁻¹ * c.1) 0 = 0 := by simp [Perm.mul_apply, hc0]
    have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * c.1) = u ∘ c.1 := by
      funext i
      simp
    have hA := hG.1.2.2.2.2.1 K F D (u ∘ σ) (w395015 w871936 σ) (C.S y) q0 (C.q y)
      w537430 w190203 (C.frob y) d (σ⁻¹ * c.1) E c.2 hτ hE (by rw [hcomp]; exact w009678)
    rw [hsymm.2.1 σ] at hA
    have w247376 : v885041 (C.S y).w579066 (u ∘ σ) c.2 = v885041 (C.S y).w579066 (u ∘ c.1) c.2 := by
      unfold v885041
      have hp : ∀ τ : Perm (Fin 4), ∏ i, (u ∘ τ) i = ∏ i, u i := fun τ => Equiv.prod_comp τ u
      rw [hp σ, hp c.1]
      simp only [Function.comp_apply, hc0]
    have he : v885041 (C.S y).w579066 (u ∘ c.1) c.2 ≤
        (C.S y).w579066 2 ^ 49 * w439130.w559789.w492462 D (C.S y).w579066 (C.S y).δ0 u := by
      have hq := w308868 y d (σ 0)
      rw [w867565, w528665] at hq
      unfold v885041 at hq ⊢
      rw [← Valuation.map_pow, ← Valuation.map_pow] at hq ⊢
      exact w378688 (C.S y) d w947021 w221876 hq
    have hsum := w892010 (C.S y).w579066 (u ∘ σ) (E - c.2) c.2
    rw [sub_add_cancel, w247376] at hsum
    exact hsum.trans (max_le hA he)
  refine ⟨?_, hbound⟩
  intro σ E hE
  have w503105 : (C.S y).w579066 2 ^ 49 < 1 := pow_lt_one₀ zero_le w740289 (by norm_num)
  exact lt_of_le_of_lt (hbound σ E hE) (mul_lt_of_lt_one_left (zero_lt_iff.2 w221876) w503105)

theorem w487600 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have h0 : S.w579066 2 < 1 := by have := S.small; simpa using this
  by_cases h2 : (2 : F) = 0
  · rw [h2, Valuation.map_zero]; exact zero_lt_one
  have hd : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have hw0 : S.w579066 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have w088828 : w875373 (S.w d 2) = 0 := by have := S.const d 2; rwa [map_ofNat] at this
  exact lt_of_le_of_lt (w901823 hd hw0 w088828 (S.w342915 2) (by rw [S.size d 2])) h0

theorem w765170 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (E E' : F) : v885041 w v E ≤ max (v885041 w v (E - E')) (v885041 w v E') := by
  have h : w E ≤ max (w (E - E')) (w E') := by
    have := w.map_add (E - E') E'; rwa [sub_add_cancel] at this
  unfold v885041
  simp only [map_div₀, map_mul, map_pow]
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (by gcongr; exact zero_le)
  · exact le_max_of_le_right (by gcongr; exact zero_le)

theorem w498166 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h : w439130.w559789.w897359 D u) (σ : Perm (Fin 4)) :
    w439130.w559789.w897359 D (u ∘ σ) where
  eq := by rw [← h.eq]; exact Equiv.sum_comp σ u
  ne := fun i => h.ne (σ i)
  off := fun i j hij => h.off (σ i) (σ j) (fun e => hij (σ.injective e))
  w727026 := by
    obtain ⟨i, j, hij⟩ := h.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem w819069 : w176095 → w200138 → w608355 fun {_ _} _ _ _ {D} u {_} C =>
    ∀ y d, w135607 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u ∧ ∀ (σ : Perm (Fin 4)) E,
      w293445 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) E →
        v885041 ((C.S y).w d) (u ∘ σ) E ≤ (C.S y).w d 2 ^ 49 * w439130.w559789.w492462 D ((C.S y).w d) ((C.S y).δ d) u := by
  intro hG hQ K F _ _ _ _ _ D u w871936 w552858 B hB C y d
  have hBA := w076096 hG hQ K F D u w871936 w552858 B hB C y d
  have hQ' := hQ K F D u w871936 w552858 B hB C
  obtain ⟨⟨hAlg, w607907, w635249, w670323, w029006, w664087⟩, -⟩ := hG
  have h2 := w487600 (C.S y) d
  have w626069 := (C.S y).ap d
  have w617340 := C.frob y d
  have key : ∀ (σ : Perm (Fin 4)) E,
      w293445 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) E → v885041 ((C.S y).w d) (u ∘ σ) E ≤
        max ((C.S y).w d 2 ^ 49 * w439130.w559789.w492462 D ((C.S y).w d) ((C.S y).δ d) u)
        (w733006 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u (σ 0)) := by
    intro σ E hE
    have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
        w293445 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ c.1) c.2 := ⟨(σ, E), rfl, hE⟩
    have w867565 : w733006 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u (σ 0) =
        v885041 ((C.S y).w d) (u ∘ hex.choose.1) hex.choose.2 := by
      unfold w733006; rw [dif_pos hex]
    have hc := hex.choose_spec
    have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * hex.choose.1) = u ∘ hex.choose.1 := by
      ext i; simp
    have hN := ((w670323 K F D (u ∘ σ) (w498166 w871936 σ) _ _ _ h2 w626069 w617340).2 E hE).2
      (σ⁻¹ * hex.choose.1) hex.choose.2 (by simp [Perm.mul_apply, hc.1])
      (by rw [hcomp]; exact hc.2)
    rw [(w607907 K F D u w871936 _ _ _ h2 w626069 w617340).2.1 σ] at hN
    have w789555 : v885041 ((C.S y).w d) (u ∘ σ) hex.choose.2 =
        v885041 ((C.S y).w d) (u ∘ hex.choose.1) hex.choose.2 := by
      unfold v885041
      simp only [Function.comp_apply, hc.1, Equiv.prod_comp]
    rw [w867565, ← w789555]
    exact le_trans (w765170 _ _ E hex.choose.2) (max_le_max hN le_rfl)
  refine ⟨fun σ E hE => lt_of_le_of_lt (key σ E hE) (max_lt ?_ ?_), fun σ E hE =>
    le_trans (key σ E hE) (max_le le_rfl (hQ'.2 y d (σ 0)))⟩
  · have hR : w439130.w559789.w492462 D ((C.S y).w d) ((C.S y).δ d) u ≠ 0 := by rw [hBA.1]; exact hBA.2
    have hp : (C.S y).w d 2 ^ 49 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 hR) hp
  · obtain ⟨Y, -, w722820, w594193⟩ := (hQ'.1.2 y).2 (σ 0) d |>.2 (by simp)
    rw [hBA.1]; exact lt_of_le_of_lt w722820 w594193

theorem w427819 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    v407895 D (g * h) = v407895 D g + v407895 D h := by
  unfold v407895
  rw [Derivation.leibniz]
  field_simp
  simp only [smul_eq_mul]
  ring

theorem w521431 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    v407895 D (g / h) = v407895 D g - v407895 D h := by
  have h1 : v407895 D (g / h * h) = v407895 D (g / h) + v407895 D h :=
    w427819 D (div_ne_zero hg hh) hh
  rw [div_mul_cancel₀ g hh] at h1
  rw [h1]; ring

theorem w477799 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    v407895 D (a / c) = v407895 D (a / b) + v407895 D (b / c) := by
  rw [w521431 D ha hc, w521431 D ha hb,
    w521431 D hb hc]; ring

theorem w568921 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) (σ : Perm (Fin 4)) : w439130.w559789.w897359 D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (fun h => hij (σ.injective h))
  w727026 := by
    obtain ⟨i, j, h⟩ := hu.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w910204 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · exact Finset.sup_le fun i _ => by
      have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
      simpa using this

theorem w428926 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [w910204]; rfl

theorem w560660 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  have h : v407895 D (u j / u i) = -v407895 D (u i / u j) := by
    rw [w521431 D (hu j) (hu i), w521431 D (hu i) (hu j)]; ring
  rw [h, neg_pow, mul_comm (u j) (u i)]
  congr 1
  rw [show (-1 : F) ^ 7 = -1 by norm_num, neg_one_mul, mul_neg, Valuation.map_neg]

theorem w993674 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    w439130.w559789.f670928 D w (u ∘ σ) = w439130.w559789.f670928 D w u := by
  unfold w439130.w559789.f670928
  simp only [w428926]
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · exact Finset.sup_le fun c _ => by
      have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
        (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
      simpa using this

theorem w603939 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {δ q : F → F} {u : Fin 4 → F}
    (hR : ∀ σ : Perm (Fin 4), w439130.w559789.w492462 D w δ (u ∘ σ) = w439130.w559789.w492462 D w δ u) (hL : w135607 D w δ q u)
    (τ : Perm (Fin 4)) : w135607 D w δ q (u ∘ τ) := by
  intro σ E hE
  rw [hR]
  exact hL (τ * σ) E hE

theorem w960589 {F : Type} (u : Fin 4 → F) :
    w023256 u = u ∘ (swap 0 2 * swap 1 3 : Perm (Fin 4)) := by
  funext i; fin_cases i <;> rfl

theorem w372266 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w859662 w u = u ∘ ((if w (u 1) < w (u 0) then swap 0 1 else 1 : Perm (Fin 4)) *
      (if w (u 3) < w (u 2) then swap 2 3 else 1 : Perm (Fin 4))) := rfl

theorem w034172 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) :
    w439130.w559789.o153732 D w (w023256 u) = w439130.w559789.o153732 D w u := by
  rw [w960589]
  unfold w439130.w559789.o153732
  rw [w428926, w428926]
  simp [swap_apply_of_ne_of_ne, max_comm]

theorem w626444 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) :
    w439130.w559789.o153732 D w (w859662 w u) = w439130.w559789.o153732 D w u := by
  rw [w372266]
  unfold w439130.w559789.o153732
  rw [w428926, w428926]
  split_ifs <;> simp [swap_apply_of_ne_of_ne, w560660 D w hu 1 0,
    w560660 D w hu 3 2]

theorem w726496 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (i : Fin 4) :
    w (u i) ≤ n746359 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem w243970 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i : Fin 4) :
    pp D w u i i = 0 := by
  unfold pp v407895
  rw [div_self (hu i), Derivation.map_one_eq_zero]
  simp

theorem w259365 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i : Fin 4)
    (hi : w (u i) ≤ w (u 3)) (h23 : w (u 2) = w (u 3)) :
    pp D w u i 2 ≤ max (pp D w u i 3) (pp D w u 2 3) := by
  have hm : v407895 D (u 2 / u 3) = -v407895 D (u 3 / u 2) := by
    rw [w521431 D (hu 2) (hu 3), w521431 D (hu 3) (hu 2)]; ring
  unfold pp
  rw [w477799 D (hu i) (hu 3) (hu 2), hm]
  simp only [div_eq_mul_inv, Valuation.map_mul, Valuation.map_pow, Valuation.map_neg, h23]
  rcases le_total (w (v407895 D (u 3 / u 2))) (w (v407895 D (u i * (u 3)⁻¹))) with h | h
  · refine le_trans ?_ (le_max_left _ _)
    have : w (v407895 D (u i * (u 3)⁻¹) + v407895 D (u 3 * (u 2)⁻¹)) ≤ w (v407895 D (u i * (u 3)⁻¹)) :=
      (Valuation.map_add _ _ _).trans (max_le le_rfl (by simpa [div_eq_mul_inv] using h))
    gcongr
  · refine le_trans ?_ (le_max_right _ _)
    have : w (v407895 D (u i * (u 3)⁻¹) + v407895 D (u 3 * (u 2)⁻¹)) ≤ w (v407895 D (u 3 * (u 2)⁻¹)) :=
      (Valuation.map_add _ _ _).trans (max_le (by simpa [div_eq_mul_inv] using h) le_rfl)
    gcongr

theorem w067131 {s Θ t : Γ} (ht : t < 1) (w155282 : Θ ≤ t) (w876940 : Θ ≤ s)
    (hs : s ≠ 0) : max (t ^ 7 * Θ ^ 4 / s ^ 3) (Θ ^ 7) ≤ 1 := by
  have w650868 : Θ ≤ 1 := w155282.trans ht.le
  refine max_le ?_ (pow_le_one₀ zero_le w650868)
  have w874173 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs
  rw [div_le_iff₀ (zero_lt_iff.2 w874173), one_mul]
  calc t ^ 7 * Θ ^ 4 ≤ 1 * Θ ^ 3 := by
        rw [pow_succ Θ 3, mul_comm (Θ ^ 3) Θ, ← mul_assoc]
        gcongr
        exact mul_le_one' (pow_le_one₀ zero_le ht.le) w650868
    _ ≤ s ^ 3 := by rw [one_mul]; exact pow_le_pow_left₀ zero_le w876940 3

theorem w203058 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (w254759 : w (b 0) ≤ w (b 1)) (hL : w (lam D b) ≠ 0)
    (w915672 : w (b 0 / b 1 * w563421 D b ^ 7) ≤ 1) : pp D w b 0 3 ≤ pp D w b 1 3 := by
  have hl : lam D b ≠ 0 := (Valuation.ne_zero_iff _).1 hL
  have hz : v407895 D (b 0 / b 3) = lam D b * (w563421 D b + 1) := by
    rw [w477799 D (hb 0) (hb 1) (hb 3)]
    have hl' : v407895 D (b 1 / b 3) ≠ 0 := hl
    unfold w563421 lam; rw [mul_add, mul_div_cancel₀ _ hl', mul_one]
  have key : w (b 0) * w (w563421 D b + 1) ^ 7 ≤ w (b 1) := by
    rcases le_or_gt (w (w563421 D b)) 1 with h | h
    · have : w (w563421 D b + 1) ≤ 1 :=
        (Valuation.map_add _ _ _).trans (max_le h (by rw [Valuation.map_one]))
      calc w (b 0) * w (w563421 D b + 1) ^ 7 ≤ w (b 0) * 1 := by
            gcongr; exact pow_le_one₀ zero_le this
        _ ≤ w (b 1) := by rw [mul_one]; exact w254759
    · have e : w (w563421 D b + 1) = w (w563421 D b) :=
        Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact h)
      have e2 : w (b 0) * w (w563421 D b) ^ 7 = w (b 0 / b 1 * w563421 D b ^ 7) * w (b 1) := by
        rw [← Valuation.map_pow, ← Valuation.map_mul, ← Valuation.map_mul]
        congr 1; field_simp [hb 1]
      rw [e, e2]
      calc w (b 0 / b 1 * w563421 D b ^ 7) * w (b 1) ≤ 1 * w (b 1) := by gcongr
        _ = w (b 1) := one_mul _
  unfold pp
  have w239942 : lam D b = v407895 D (b 1 / b 3) := rfl
  rw [hz, ← w239942, mul_pow]
  simp only [Valuation.map_mul, Valuation.map_pow]
  apply div_le_div_of_nonneg_right ?_ zero_le
  calc w (b 0) * w (b 3) * (w (lam D b) ^ 7 * w (w563421 D b + 1) ^ 7)
      = (w (b 0) * w (w563421 D b + 1) ^ 7) * (w (b 3) * w (lam D b) ^ 7) := by ac_rfl
    _ ≤ w (b 1) * (w (b 3) * w (lam D b) ^ 7) := by gcongr
    _ = w (b 1) * w (b 3) * w (lam D b) ^ 7 := by ac_rfl

theorem w215665 {F : Type} [Field F] (w : Valuation F Γ) {b : Fin 4 → F}
    (hsum : ∑ i, b i = 0) (h23 : w (b 2) ≤ w (b 3)) (h3 : w (b 3) = n746359 w b)
    (hs : w (b 0 + b 1) < n746359 w b) : w (b 2) = w (b 3) := by
  refine le_antisymm h23 (not_lt.1 fun h => ?_)
  have e : b 2 + b 3 = -(b 0 + b 1) := by
    rw [Fin.sum_univ_four] at hsum; linear_combination hsum
  have := Valuation.map_add_eq_of_lt_right w h
  rw [e, Valuation.map_neg, h3] at this
  exact (ne_of_lt hs) this

theorem w364870 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hsum : ∑ i, b i = 0) (w254759 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (h3 : w (b 3) = n746359 w b) (hs : w (b 0 + b 1) < n746359 w b) (hL : w (lam D b) ≠ 0)
    (w915672 : w (b 0 / b 1 * w563421 D b ^ 7) ≤ 1) (hnn : w439130.w559789.o153732 D w b < w439130.w559789.f670928 D w b) :
    w439130.w559789.f670928 D w b = pp D w b 1 3 := by
  have w417024 := w215665 w hsum h23 h3 hs
  have w061671 := w203058 D w hb w254759 hL w915672
  have w214862 : w (b 0) ≤ w (b 3) := w254759.trans (h3 ▸ w726496 w b 1)
  have h13 : w (b 1) ≤ w (b 3) := h3 ▸ w726496 w b 1
  have w308836 := w259365 D w hb 0 w214862 w417024
  have w967918 := w259365 D w hb 1 h13 w417024
  have w419095 := w560660 D w hb
  have w334632 : pp D w b 0 1 ≤ w439130.w559789.o153732 D w b := le_max_left _ _
  have w910547 : pp D w b 2 3 ≤ w439130.w559789.o153732 D w b := le_max_right _ _
  set X := pp D w b 1 3
  have all : ∀ i j, pp D w b i j ≤ max X (w439130.w559789.o153732 D w b) := by
    intro i j
    have A := le_trans w334632 (le_max_right X (w439130.w559789.o153732 D w b))
    have B := le_trans w910547 (le_max_right X (w439130.w559789.o153732 D w b))
    have C := le_trans w061671 (le_max_left X (w439130.w559789.o153732 D w b))
    have E := w308836.trans (max_le_max w061671 w910547)
    have G := w967918.trans (max_le_max (le_refl X) w910547)
    have H := le_max_left X (w439130.w559789.o153732 D w b)
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, w243970 D w hb]
    · exact zero_le
    · exact A
    · exact E
    · exact C
    · rw [w419095]; exact A
    · exact zero_le
    · exact G
    · exact H
    · rw [w419095]; exact E
    · rw [w419095]; exact G
    · exact zero_le
    · exact B
    · rw [w419095]; exact C
    · rw [w419095]; exact H
    · rw [w419095]; exact B
    · exact zero_le
  have hle : w439130.w559789.f670928 D w b ≤ max X (w439130.w559789.o153732 D w b) := Finset.sup_le fun c _ => all c.1 c.2
  have w112245 : X ≤ w439130.w559789.f670928 D w b :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w b c.1 c.2) (Finset.mem_univ (1, 3))
  refine le_antisymm ?_ w112245
  rcases le_total X (w439130.w559789.o153732 D w b) with h | h
  · rw [max_eq_right h] at hle; exact absurd (lt_of_lt_of_le hnn hle) (lt_irrefl _)
  · rwa [max_eq_left h] at hle

theorem w225327 {F : Type} [Field F] (w : Valuation F Γ) {b : Fin 4 → F}
    (w254759 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3)) (h3 : w (b 3) = n746359 w b) :
    v081207 w b = w (b 1 / b 3) := by
  unfold v081207
  rw [max_eq_right w254759, max_eq_right h23,
    min_eq_left (h3 ▸ w726496 w b 1), ← h3, Valuation.map_div]

theorem w796189 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (h3 : w (b 3) = n746359 w b) : pp D w b 1 3 = w (b 1 / b 3 * lam D b ^ 7) := by
  unfold pp lam
  rw [← h3, ← Valuation.map_pow, ← Valuation.map_div]
  congr 1
  field_simp [hb 3]

theorem w242727 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hsum : ∑ i, b i = 0) (w254759 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (h3 : w (b 3) = n746359 w b) (hs : w (b 0 + b 1) < n746359 w b) (hL : w (lam D b) ≠ 0)
    (w915672 : w (b 0 / b 1 * w563421 D b ^ 7) ≤ 1) (hnn : w439130.w559789.o153732 D w b < w439130.w559789.f670928 D w b)
    (w857782 : ¬ w623087 D w b → w439130.w559789.w492462 D w δ b = (v081207 w b * w439130.w559789.f670928 D w b) ^ 14)
    (w944431 : w623087 D w b → w439130.w559789.w492462 D w δ b = (v081207 w b * w439130.w559789.f670928 D w b) ^ 6 * w439130.w559789.w541482 D w δ b ^ 8) :
    if w (b 0 + b 1) < w (b 1) then
      w439130.w559789.w492462 D w δ b * w (b 1 / b 3) ^ 28 = w (b 1 * w793085 D δ b / lam D b) ^ 56 * w (lam D b) ^ 98
    else w439130.w559789.w492462 D w δ b = w (b 1 / b 3) ^ 28 * w (lam D b) ^ 98 := by
  have hl : lam D b ≠ 0 := (Valuation.ne_zero_iff _).1 hL
  have hep : w439130.w559789.f670928 D w b = w (b 1 / b 3 * lam D b ^ 7) := by
    rw [w364870 D w hb hsum w254759 h23 h3 hs hL w915672 hnn,
      w796189 D w hb h3]
  have w890153 := w225327 w w254759 h23 h3
  have w993545 : w623087 D w b ↔ w (b 0 + b 1) < w (b 1) :=
    ⟨fun h => h.2.1, fun h => ⟨hnn, h, h3 ▸ hs⟩⟩
  split_ifs with hc
  · rw [w944431 (w993545.2 hc), w890153, hep]
    have w704676 : w (b 0) = w (b 1) := by
      refine le_antisymm w254759 (not_lt.1 fun h => ?_)
      rw [Valuation.map_add_eq_of_lt_right w h] at hc
      exact lt_irrefl _ hc
    have w417024 := w215665 w hsum h23 h3 hs
    have hjs : w439130.w559789.w541482 D w δ b = w (b 1 * b 1 * b 3 * b 3 * w793085 D δ b ^ 7 * b 3 ^ 3) := by
      unfold w439130.w559789.w541482
      rw [if_pos (w993545.2 hc), Fin.prod_univ_four, ← h3]
      simp only [Valuation.map_mul, Valuation.map_pow, w704676, w417024]
    rw [hjs]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    field_simp [hb 3]
  · have hn : ¬ w623087 D w b := fun h => hc (w993545.1 h)
    rw [w857782 hn, w890153, hep]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    ring

theorem w071580 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (w859662 w u 0) ≤ w (w859662 w u 1) ∧ w (w859662 w u 2) ≤ w (w859662 w u 3) := by
  unfold w859662
  split_ifs with h1 h2 h2 <;> simp only [Function.comp, Perm.coe_one, id,
      swap_apply_left, swap_apply_right, swap_apply_of_ne_of_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true] <;> refine ⟨?_, ?_⟩ <;>
    first | exact le_of_lt ‹_› | exact not_lt.1 ‹_›

theorem w549474 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w859662 w u 0 + w859662 w u 1 = u 0 + u 1 := by
  unfold w859662
  split_ifs <;> simp [swap_apply_of_ne_of_ne, add_comm]

theorem w573253 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) :
    lam D (w023256 b) = -lam D b := by
  show v407895 D (b 3 / b 1) = -v407895 D (b 1 / b 3)
  rw [w521431 D (hb 3) (hb 1), w521431 D (hb 1) (hb 3)]; ring

theorem w970867 : w176095 → w775528 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F) (Θ : Γ),
    w 2 < 1 → v090508 2 w δ → w702175 w δ q → w135607 D w δ q u → w439130.w559789.o153732 D w u < w439130.w559789.f670928 D w u →
    w (u 0 + u 1) < n746359 w u → w (lam D (w859662 w u)) ≠ 0 → Θ ≠ 0 → Θ ≤ w 2 →
    (∀ b ∈ [w859662 w u, w023256 (w859662 w u)], w (b 3) = n746359 w b → Θ ≤ w (b 1 / b 3) ∧
      w ((b 0 + b 1) / b 3) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
      w (b 0 / b 1 * w563421 D b ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (b 1 / b 3) ^ 3) (Θ ^ 7)) →
    ∀ b ∈ [w859662 w u, w023256 (w859662 w u)], w (b 3) = n746359 w b →
      if w (b 0 + b 1) < w (b 1) then
        w439130.w559789.w492462 D w δ u * w (b 1 / b 3) ^ 28 = w (b 1 * w793085 D δ b / lam D b) ^ 56 * w (lam D b) ^ 98
      else w439130.w559789.w492462 D w δ u = w (b 1 / b 3) ^ 28 * w (lam D b) ^ 98 := by
  intro G K F _ _ _ _ _ D u hu w δ q Θ h2 hap w613992 w800715 hnn hs w262360 _ w155282 w005232 b w367314 h3
  have hsy := (G.1.2.1 K F D u hu w δ q h2 hap w613992).2.1
  have w713276 := hu.ne
  obtain ⟨c1, -, w915672⟩ := w005232 b w367314 h3
  have w657564 : b = w859662 w u ∨ b = w023256 (w859662 w u) := by simpa using w367314
  obtain ⟨σ, w985405, w254759, h23, w718680, w836084, w995022⟩ : ∃ σ : Perm (Fin 4), b = u ∘ σ ∧
      w (b 0) ≤ w (b 1) ∧ w (b 2) ≤ w (b 3) ∧ w (b 0 + b 1) < n746359 w u ∧ w (lam D b) ≠ 0 ∧
      w439130.w559789.o153732 D w b = w439130.w559789.o153732 D w u := by
    have w721173 := w071580 w u
    rcases w657564 with h | h <;> rw [h]
    · exact ⟨_, w372266 w u, w721173.1, w721173.2, by rw [w549474]; exact hs,
        w262360, w626444 D w w713276⟩
    · have hsn : ∀ i, w859662 w u i ≠ 0 := by
        rw [w372266]; exact fun i => w713276 _
      have hss : w439130.w559789.w897359 D (w859662 w u) := by
        rw [w372266]; exact w568921 hu _
      have e : w023256 (w859662 w u) 0 + w023256 (w859662 w u) 1 = -(w859662 w u 0 + w859662 w u 1) := by
        have := hss.eq
        rw [Fin.sum_univ_four] at this
        show w859662 w u 2 + w859662 w u 3 = _
        linear_combination this
      obtain ⟨π, hπ⟩ : ∃ π : Perm (Fin 4), w859662 w u = u ∘ π := ⟨_, w372266 w u⟩
      refine ⟨π * (swap 0 2 * swap 1 3), by rw [w960589, hπ]; rfl, w721173.2, w721173.1,
        ?_, ?_, ?_⟩
      · rw [e, Valuation.map_neg, w549474]; exact hs
      · rw [w573253 D hsn, Valuation.map_neg]; exact w262360
      · rw [w034172, w626444 D w w713276]
  subst w985405
  have hbs : w439130.w559789.w897359 D (u ∘ σ) := w568921 hu σ
  have hb := hbs.ne
  have w899916 : w135607 D w δ q (u ∘ σ) := w603939 hsy w800715 σ
  have hnn' : w439130.w559789.o153732 D w (u ∘ σ) < w439130.w559789.f670928 D w (u ∘ σ) := by
    rw [w995022, w993674]; exact hnn
  have T := G.1.2.2.2.2.2 K F D (u ∘ σ) hbs w δ q h2 hap w613992 w899916 hnn'
  have hs0 : w ((u ∘ σ) 1 / (u ∘ σ) 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (hb 1) (hb 3))
  have w688658 := w915672.trans (w067131 h2 w155282 c1 hs0)
  have := w242727 D w δ hb hbs.eq w254759 h23 h3
    (by rw [w910204]; exact w718680) w836084 w688658 hnn' (fun h => (T.2.1 h).2)
    (fun h => (T.2.2 h).1)
  rwa [hsy σ] at this

def w538437 : Γ →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative
    { toFun := fun x => toLex ((ofLex x).1, (0 : ℤ))
      map_zero' := rfl
      map_add' := fun _ _ => rfl })

theorem w689322 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    w538437 (a : Γ) = ((Multiplicative.ofAdd
      (toLex ((ofLex (Multiplicative.toAdd a)).1, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem w310034 (x : Γ) (hx : x ≠ 0) :
    w538437 x ≠ 0 ∧ w553964 (w538437 x) = w553964 x ∧
      w875373 (w538437 x) = 0 := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
    rw [w689322]
    refine ⟨WithZero.coe_ne_zero, ?_, ?_⟩
    · unfold w553964
      rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe,
        WithZero.unzero_coe]
      rfl
    · unfold w875373
      rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
      simp

theorem w819432 (x : Γ) (hx : w875373 x = 0) : w538437 x = x := by
  induction x using WithZero.recZeroCoe with
  | zero => exact map_zero _
  | coe a =>
    unfold w875373 at hx
    rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe, neg_eq_zero] at hx
    rw [w689322]
    congr 1
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    simp only [toAdd_ofAdd, ofLex_toLex]
    exact Prod.ext rfl hx.symm

theorem w602567 : Monotone w538437 := by
  intro x y h
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact zero_le
  have hy : y ≠ 0 := fun hy => hx (le_antisymm (hy ▸ h) zero_le)
  obtain ⟨hx1, hx2, hx3⟩ := w310034 x hx
  obtain ⟨hy1, hy2, w722886⟩ := w310034 y hy
  exact w901823 hx1 hy1 hx3 w722886 (by rw [hx2, hy2]; exact w591046 hx h)

theorem w802619 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (g : F) :
    w538437 (S.w d g) = S.w579066 g := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero, Valuation.map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have h0 : S.w579066 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  obtain ⟨hr, hlg, w088828⟩ := w310034 _ h1
  apply le_antisymm
  · exact w901823 hr h0 w088828 (S.w342915 g) (by rw [hlg, S.size])
  · exact w901823 h0 hr (S.w342915 g) w088828 (by rw [hlg, S.size])

theorem w362213 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : v407895 D g⁻¹ = -v407895 D g := by
  by_cases hg : g = 0
  · simp [v407895, hg]
  unfold v407895
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem w679733 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (g h : F) :
    v (g * h * v407895 D (g / h) ^ 7) = v (h * g * v407895 D (h / g) ^ 7) := by
  rw [← inv_div g h, w362213, Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm g h]

theorem w283733 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (w254759 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3)) :
    n746359 w b = max (w (b 1)) (w (b 3)) := by
  unfold n746359
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact le_max_of_le_left w254759
    · exact le_max_left _ _
    · exact le_max_of_le_right h23
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))
      (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3))

theorem w869338 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) :
    (∀ i, ∃ j, w859662 w u i = u j) ∧
    (w859662 w u 0 + w859662 w u 1 = u 0 + u 1 ∧ w859662 w u 2 + w859662 w u 3 = u 2 + u 3) ∧
    (∀ v : Valuation F Γ,
      v (w859662 w u 0 * w859662 w u 1 * v407895 D (w859662 w u 0 / w859662 w u 1) ^ 7) =
        v (u 0 * u 1 * v407895 D (u 0 / u 1) ^ 7) ∧
      v (w859662 w u 2 * w859662 w u 3 * v407895 D (w859662 w u 2 / w859662 w u 3) ^ 7) =
        v (u 2 * u 3 * v407895 D (u 2 / u 3) ^ 7)) ∧
    w (w859662 w u 0) ≤ w (w859662 w u 1) ∧ w (w859662 w u 2) ≤ w (w859662 w u 3) := by
  unfold w859662
  split_ifs with h1 h2 h2
  all_goals simp only [Function.comp_apply, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_def]
  all_goals norm_num
  · exact ⟨⟨add_comm _ _, add_comm _ _⟩,
      fun v => ⟨by simpa using w679733 D v (u 1) (u 0),
      by simpa using w679733 D v (u 3) (u 2)⟩, h1.le, h2.le⟩
  · exact ⟨add_comm _ _, fun v => by simpa using w679733 D v (u 1) (u 0), h1.le,
      not_lt.mp h2⟩
  · exact ⟨add_comm _ _, fun v => by simpa using w679733 D v (u 3) (u 2),
      not_lt.mp h1, h2.le⟩
  · exact ⟨not_lt.mp h1, not_lt.mp h2⟩

theorem w964878 {a : Γ} (h : a < 1) (n : ℕ) : a ^ (n + 1) < 1 := by
  rw [pow_succ']
  exact mul_lt_of_lt_of_le_one h (Right.pow_le_one_of_le h.le)

theorem w627115 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (b : Fin 4 → F) (Θ : Γ)
    (hsum : b 0 + b 1 + b 2 + b 3 = 0) (h0 : b 0 ≠ 0) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hl : lam D b ≠ 0) (w254759 : v (b 0) ≤ v (b 1)) (h13 : v (b 1) ≤ v (b 3))
    (h2 : v 2 < 1) (hΘ : Θ ≠ 0) (w155282 : Θ ≤ v 2) (c1 : Θ ≤ v (b 1 / b 3))
    (c2 : v ((b 0 + b 1) / b 3) ^ 7 ≤ max (v 2 ^ 7 * Θ ^ 4) (Θ ^ 7))
    (w915672 : v (b 0 / b 1 * w563421 D b ^ 7) ≤ max (v 2 ^ 7 * Θ ^ 4 / v (b 1 / b 3) ^ 3) (Θ ^ 7)) :
    v (b 0 + b 1) < v (b 3) ∧
    v (b 0 * b 1 * v407895 D (b 0 / b 1) ^ 7) < v (b 1 * b 3 * v407895 D (b 1 / b 3) ^ 7) ∧
    v (b 2 * b 3 * v407895 D (b 2 / b 3) ^ 7) < v (b 1 * b 3 * v407895 D (b 1 / b 3) ^ 7) := by
  have w667311 : v407895 D (b 1 / b 3) ≠ 0 := hl
  have w677075 : 0 < v (b 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).2 h3)
  have w511562 : 0 < Θ := zero_lt_iff.mpr hΘ
  have w650868 : Θ < 1 := lt_of_le_of_lt w155282 h2
  have hM : max (v 2 ^ 7 * Θ ^ 4) (Θ ^ 7) < Θ := by
    apply max_lt
    · have : v 2 ^ 7 * Θ ^ 3 < 1 := mul_lt_of_lt_of_le_one (w964878 h2 6)
        (Right.pow_le_one_of_le w650868.le)
      calc v 2 ^ 7 * Θ ^ 4 = v 2 ^ 7 * Θ ^ 3 * Θ := by rw [pow_succ Θ 3, mul_assoc]
        _ < Θ := mul_lt_of_lt_one_left w511562 this
    · calc Θ ^ 7 = Θ ^ 6 * Θ := pow_succ Θ 6
        _ < Θ := mul_lt_of_lt_one_left w511562 (w964878 w650868 5)
  have he : v ((b 0 + b 1) / b 3) < 1 := by
    by_contra hcon
    have := one_le_pow₀ (n := 7) (not_lt.mp hcon)
    exact lt_irrefl (1 : Γ) (lt_of_le_of_lt (this.trans c2) (hM.trans w650868))
  have hA : v (b 0 + b 1) < v (b 3) := by
    have : v (b 0 + b 1) = v ((b 0 + b 1) / b 3) * v (b 3) := by
      rw [← Valuation.map_mul, div_mul_cancel₀ _ h3]
    rw [this]
    exact mul_lt_of_lt_one_left w677075 he
  have hX1 : v (b 1 / b 3) ≤ 1 := by rw [map_div₀]; exact (div_le_one₀ w677075).mpr h13
  have w437185 : 0 < v (b 1 / b 3) := lt_of_lt_of_le w511562 c1
  have hrX : v (b 0 / b 1 * w563421 D b ^ 7) * v (b 1 / b 3) < 1 := by
    rcases le_max_iff.mp w915672 with hr | hr
    · have w555566 : 0 < v (b 1 / b 3) ^ 3 := zero_lt_iff.mpr (pow_ne_zero _ w437185.ne')
      have hX2 : 0 < v (b 1 / b 3) ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ w437185.ne')
      have w456038 : v (b 0 / b 1 * w563421 D b ^ 7) * v (b 1 / b 3) ^ 3 ≤ v 2 ^ 7 * Θ ^ 4 :=
        (le_div_iff₀ w555566).mp hr
      have w475049 : v 2 ^ 7 * Θ ^ 4 < v (b 1 / b 3) ^ 2 := by
        have : v 2 ^ 7 * Θ ^ 2 < 1 := mul_lt_of_lt_of_le_one (w964878 h2 6)
          (Right.pow_le_one_of_le w650868.le)
        calc v 2 ^ 7 * Θ ^ 4 = v 2 ^ 7 * Θ ^ 2 * Θ ^ 2 := by rw [mul_assoc, ← pow_add]
          _ < Θ ^ 2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hΘ)) this
          _ ≤ v (b 1 / b 3) ^ 2 := pow_le_pow_left' c1 2
      have w303567 : v (b 0 / b 1 * w563421 D b ^ 7) * v (b 1 / b 3) * v (b 1 / b 3) ^ 2 <
          1 * v (b 1 / b 3) ^ 2 := by
        rw [one_mul, mul_assoc, ← pow_succ']
        exact lt_of_le_of_lt w456038 w475049
      exact lt_of_mul_lt_mul_right' w303567
    · calc v (b 0 / b 1 * w563421 D b ^ 7) * v (b 1 / b 3) ≤ Θ ^ 7 * 1 := mul_le_mul' hr hX1
        _ < 1 := by rw [mul_one]; exact w964878 w650868 6
  have w631490 : 0 < v (b 1 * b 3 * v407895 D (b 1 / b 3) ^ 7) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]
    exact mul_ne_zero (mul_ne_zero h1 h3) (pow_ne_zero _ w667311)
  refine ⟨hA, ?_, ?_⟩
  · have e : b 0 * b 1 * v407895 D (b 0 / b 1) ^ 7 =
        (b 0 / b 1 * w563421 D b ^ 7 * (b 1 / b 3)) * (b 1 * b 3 * v407895 D (b 1 / b 3) ^ 7) := by
      unfold w563421 lam
      field_simp
    rw [e, Valuation.map_mul v _ (b 1 * b 3 * v407895 D (b 1 / b 3) ^ 7),
      Valuation.map_mul v (b 0 / b 1 * w563421 D b ^ 7) (b 1 / b 3)]
    exact mul_lt_of_lt_one_left w631490 hrX
  have hb2 : b 2 = -(b 0 + b 1) + -b 3 := by linear_combination hsum
  have w291978 : v (b 2) = v (b 3) := by
    rw [hb2, Valuation.map_add_eq_of_lt_right v
      (by rw [Valuation.map_neg, Valuation.map_neg]; exact hA), Valuation.map_neg]
  have w376289 : b 2 ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at w291978
    exact h3 ((Valuation.zero_iff v).1 w291978.symm)
  have hD : D (b 2 / b 3) =
      -(b 0 / b 3 * v407895 D (b 0 / b 1) + (b 0 + b 1) / b 3 * v407895 D (b 1 / b 3)) := by
    have e1 : b 2 / b 3 = -(b 0 / b 1 * (b 1 / b 3)) - b 1 / b 3 - 1 := by
      rw [hb2]; field_simp; ring
    rw [e1, map_sub, map_sub, map_neg, Derivation.leibniz, Derivation.map_one_eq_zero]
    unfold v407895
    simp only [smul_eq_mul]
    field_simp
    ring
  have hΛ : 0 < v (lam D b) ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ ((Valuation.ne_zero_iff v).2 hl))
  have w600442 : 0 < v (b 1 / b 3) * v (lam D b) ^ 7 :=
    zero_lt_iff.mpr (mul_ne_zero w437185.ne' (pow_ne_zero _ ((Valuation.ne_zero_iff v).2 hl)))
  have w862861 : v (D (b 2 / b 3)) ^ 7 < v (b 1 / b 3) * v (lam D b) ^ 7 := by
    rw [hD, Valuation.map_neg]
    rcases le_max_iff.mp (Valuation.map_add v (b 0 / b 3 * v407895 D (b 0 / b 1))
      ((b 0 + b 1) / b 3 * v407895 D (b 1 / b 3))) with h | h
    · refine lt_of_le_of_lt (pow_le_pow_left' h 7) ?_
      have key : (b 0 / b 3 * v407895 D (b 0 / b 1)) ^ 7 = ((b 0 / b 1) ^ 6 * (b 1 / b 3) ^ 5) *
          ((b 0 / b 1 * w563421 D b ^ 7) * (b 1 / b 3)) * (b 1 / b 3 * lam D b ^ 7) := by
        unfold w563421
        field_simp
      have hq : v (b 0 / b 1) ≤ 1 := by
        rw [map_div₀]
        exact (div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).2 h1))).mpr w254759
      rw [← Valuation.map_pow, key, Valuation.map_mul v (_ * _) (b 1 / b 3 * lam D b ^ 7),
        Valuation.map_mul v ((b 0 / b 1) ^ 6 * (b 1 / b 3) ^ 5) _,
        Valuation.map_mul v (b 1 / b 3) (lam D b ^ 7), Valuation.map_pow v (lam D b),
        Valuation.map_mul v (b 0 / b 1 * w563421 D b ^ 7) (b 1 / b 3)]
      apply mul_lt_of_lt_one_left w600442
      rw [mul_comm]
      refine mul_lt_of_lt_of_le_one hrX ?_
      rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
      exact mul_le_one' (Right.pow_le_one_of_le hq) (Right.pow_le_one_of_le hX1)
    · refine lt_of_le_of_lt (pow_le_pow_left' h 7) ?_
      rw [Valuation.map_mul, mul_pow]
      exact MulPosStrictMono.mul_lt_mul_of_pos_right hΛ
        (lt_of_le_of_lt c2 (lt_of_lt_of_le hM c1))
  have e2 : b 2 * b 3 * v407895 D (b 2 / b 3) ^ 7 = (b 3 / b 2) ^ 6 * (D (b 2 / b 3) ^ 7 * b 3 ^ 2) := by
    unfold v407895
    field_simp
  have w694113 : b 1 * b 3 * v407895 D (b 1 / b 3) ^ 7 = (b 1 / b 3 * lam D b ^ 7) * b 3 ^ 2 := by
    unfold lam
    field_simp
  have h32 : v (b 3 / b 2) = 1 := by rw [map_div₀, w291978, div_self w677075.ne']
  rw [e2, w694113, Valuation.map_mul v ((b 3 / b 2) ^ 6), Valuation.map_pow v (b 3 / b 2), h32, one_pow,
    one_mul, Valuation.map_mul, Valuation.map_mul v (b 1 / b 3 * lam D b ^ 7),
    Valuation.map_pow v (D (b 2 / b 3)), Valuation.map_mul v (b 1 / b 3),
    Valuation.map_pow v (lam D b)]
  exact MulPosStrictMono.mul_lt_mul_of_pos_right
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).2 (pow_ne_zero 2 h3))) w862861

theorem w280179 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (j : Fin 4) : w (u j) ≤ n746359 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j)

theorem w217185 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (w713276 : ∀ i, u i ≠ 0) (i j : Fin 4)
    (w254759 : w (u 0 * u 1 * v407895 D (u 0 / u 1) ^ 7) < w (u i * u j * v407895 D (u i / u j) ^ 7))
    (h23 : w (u 2 * u 3 * v407895 D (u 2 / u 3) ^ 7) < w (u i * u j * v407895 D (u i / u j) ^ 7)) :
    w439130.w559789.o153732 D w u < w439130.w559789.f670928 D w u := by
  have hA : 0 < n746359 w u := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).2 (w713276 0)))
    (w280179 w u 0)
  have hinv : 0 < (n746359 w u ^ 2)⁻¹ := zero_lt_iff.mpr (inv_ne_zero (pow_ne_zero 2 hA.ne'))
  unfold w439130.w559789.o153732 w439130.w559789.f670928
  refine lt_of_lt_of_le ?_
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j)))
  apply max_lt
  · simp only [pp]
    rw [div_eq_mul_inv _ (n746359 w u ^ 2), div_eq_mul_inv _ (n746359 w u ^ 2)]
    exact MulPosStrictMono.mul_lt_mul_of_pos_right hinv w254759
  · simp only [pp]
    rw [div_eq_mul_inv _ (n746359 w u ^ 2), div_eq_mul_inv _ (n746359 w u ^ 2)]
    exact MulPosStrictMono.mul_lt_mul_of_pos_right hinv h23

theorem w580553 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hsum : u 0 + u 1 + u 2 + u 3 = 0)
    (w713276 : ∀ i, u i ≠ 0) (S : v895175 2 K F D) (d : S.Dir) (L Θ : Γ) (hL : L ≠ 0) (hΘ : Θ ≠ 0)
    (w248932 : w875373 Θ = 0) (h2 : Θ ≤ S.w579066 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    S.w579066 (u 0 + u 1) < n746359 S.w579066 u ∧ w439130.w559789.o153732 D S.w579066 u < w439130.w559789.f670928 D S.w579066 u := by
  obtain ⟨w605702, -, w119855, w775326⟩ := h1
  obtain ⟨w660186, ⟨w411156, w249091⟩, hP, w384432, w663212⟩ := w869338 D (S.w d) u
  have w503105 : S.w579066 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  have w239942 : lam D (w859662 (S.w d) u) ≠ 0 := fun h => hL (by rw [← w605702, h, Valuation.map_zero])
  have w667311 : lam D (w023256 (w859662 (S.w d) u)) ≠ 0 := by
    have e : lam D (w023256 (w859662 (S.w d) u)) = -lam D (w859662 (S.w d) u) := by
      unfold lam
      rw [← w362213, inv_div]
      rfl
    rw [e]
    exact neg_ne_zero.mpr w239942
  have hsum' : w859662 (S.w d) u 0 + w859662 (S.w d) u 1 + w859662 (S.w d) u 2 + w859662 (S.w d) u 3 = 0 := by
    rw [add_assoc (w859662 (S.w d) u 0 + w859662 (S.w d) u 1), w411156, w249091, ← add_assoc]
    exact hsum
  have key : ∀ b : Fin 4 → F, (∀ i, ∃ j, b i = u j) → lam D b ≠ 0 →
      b 0 + b 1 + b 2 + b 3 = 0 → S.w d (b 0) ≤ S.w d (b 1) → S.w d (b 3) = n746359 (S.w d) b →
      w960669 D (S.w d) (S.δ d) b Θ →
      S.w579066 (b 0 + b 1) < S.w579066 (b 3) ∧
      S.w579066 (b 0 * b 1 * v407895 D (b 0 / b 1) ^ 7) < S.w579066 (b 1 * b 3 * v407895 D (b 1 / b 3) ^ 7) ∧
      S.w579066 (b 2 * b 3 * v407895 D (b 2 / b 3) ^ 7) < S.w579066 (b 1 * b 3 * v407895 D (b 1 / b 3) ^ 7) := by
    intro b hbu hl hbs w254759 h3 hH
    obtain ⟨c1, c2, w915672, -, -⟩ := hH h3
    have w156631 : ∀ i, b i ≠ 0 := fun i => by
      obtain ⟨j, hj⟩ := hbu i
      rw [hj]
      exact w713276 j
    have h13 : S.w d (b 1) ≤ S.w d (b 3) := h3 ▸ w280179 (S.w d) b 1
    have w306810 := w602567 c1
    have w895170 := w602567 c2
    have w688658 := w602567 w915672
    simp only [map_pow, map_mul, map_div₀, w602567.map_max,
      w819432 Θ w248932, w802619] at w306810 w895170 w688658
    exact w627115 D S.w579066 b Θ hbs (w156631 0) (w156631 1) (w156631 3) hl
      (w008768 S d w254759) (w008768 S d h13) w503105 hΘ h2
      (by simpa only [map_div₀] using w306810) (by simpa only [map_pow, map_mul, map_div₀] using w895170)
      (by simpa only [map_pow, map_mul, map_div₀] using w688658)
  rcases le_total (S.w d (w859662 (S.w d) u 1)) (S.w d (w859662 (S.w d) u 3)) with hc | hc
  · obtain ⟨w456038, w475049, w303567⟩ := key (w859662 (S.w d) u) w660186 w239942 hsum' w384432
      (by rw [w283733 (S.w d) _ w384432 w663212, max_eq_right hc]) (w119855)
    obtain ⟨i, hi⟩ := w660186 1
    obtain ⟨j, hj⟩ := w660186 3
    refine ⟨?_, ?_⟩
    · rw [← w411156]
      exact lt_of_lt_of_le w456038 (hj ▸ w280179 S.w579066 u j)
    · apply w217185 D S.w579066 u w713276 i j
      · rw [← (hP S.w579066).1, ← hi, ← hj]
        exact w475049
      · rw [← (hP S.w579066).2, ← hi, ← hj]
        exact w303567
  · have hnA : n746359 (S.w d) (w023256 (w859662 (S.w d) u)) =
        max (S.w d (w859662 (S.w d) u 3)) (S.w d (w859662 (S.w d) u 1)) :=
      w283733 (S.w d) (w023256 (w859662 (S.w d) u)) w663212 w384432
    have hbu : ∀ i, ∃ j, w023256 (w859662 (S.w d) u) i = u j := by
      intro i
      fin_cases i
      · exact w660186 2
      · exact w660186 3
      · exact w660186 0
      · exact w660186 1
    obtain ⟨w456038, w475049, w303567⟩ := key (w023256 (w859662 (S.w d) u)) hbu w667311
      (by
        change w859662 (S.w d) u 2 + w859662 (S.w d) u 3 + w859662 (S.w d) u 0 + w859662 (S.w d) u 1 = 0
        rw [← hsum']
        ring)
      w663212 (by rw [hnA, max_eq_right hc]; rfl) w775326
    change S.w579066 (w859662 (S.w d) u 2 + w859662 (S.w d) u 3) < S.w579066 (w859662 (S.w d) u 1) at w456038
    change S.w579066 (w859662 (S.w d) u 2 * w859662 (S.w d) u 3 * v407895 D (w859662 (S.w d) u 2 / w859662 (S.w d) u 3) ^ 7) <
      S.w579066 (w859662 (S.w d) u 3 * w859662 (S.w d) u 1 * v407895 D (w859662 (S.w d) u 3 / w859662 (S.w d) u 1) ^ 7) at w475049
    change S.w579066 (w859662 (S.w d) u 0 * w859662 (S.w d) u 1 * v407895 D (w859662 (S.w d) u 0 / w859662 (S.w d) u 1) ^ 7) <
      S.w579066 (w859662 (S.w d) u 3 * w859662 (S.w d) u 1 * v407895 D (w859662 (S.w d) u 3 / w859662 (S.w d) u 1) ^ 7) at w303567
    obtain ⟨i, hi⟩ := w660186 3
    obtain ⟨j, hj⟩ := w660186 1
    refine ⟨?_, ?_⟩
    · have e : u 0 + u 1 = -(w859662 (S.w d) u 2 + w859662 (S.w d) u 3) := by
        rw [w249091]
        linear_combination hsum
      rw [e, Valuation.map_neg]
      exact lt_of_lt_of_le w456038 (hj ▸ w280179 S.w579066 u j)
    · apply w217185 D S.w579066 u w713276 i j
      · rw [← (hP S.w579066).1, ← hi, ← hj]
        exact w303567
      · rw [← (hP S.w579066).2, ← hi, ← hj]
        exact w475049

theorem w819268 : w176095 → w200138 → w608355 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, v081207 ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → w875373 L = 0 → Θ ≠ 0 → w875373 Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).w579066 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      (C.S y).w579066 (u 0 + u 1) < n746359 (C.S y).w579066 u ∧ w439130.w559789.o153732 D (C.S y).w579066 u < w439130.w559789.f670928 D (C.S y).w579066 u := by
  intro hG hQ K F _ _ _ _ _ D u w871936 w552858 B hB C hx L Θ hL w270582 hΘ w248932 y d h2 h1
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := w871936.eq
    rwa [Fin.sum_univ_four] at this
  exact w580553 u hsum w871936.ne (C.S y) d L Θ hL hΘ w248932 h2 h1

theorem w165922 (c : Multiplicative (ℝ ×ₗ ℤ)) :
    w875373 (c : Γ) = -(ofLex (Multiplicative.toAdd c)).2 := by
  unfold w875373
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem w011316 {x y : Γ} (hx : w875373 x = 0) (hy : w875373 y = 0) : w875373 (x * y) = 0 := by
  by_cases hx0 : x = 0
  · rw [hx0, zero_mul]; exact hx0 ▸ hx
  by_cases hy0 : y = 0
  · rw [hy0, mul_zero]; exact hy0 ▸ hy
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx0
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy0
  rw [← WithZero.coe_mul, w165922]
  rw [w165922] at hx hy
  rw [toAdd_mul, ofLex_add, Prod.snd_add]
  omega

theorem w537015 {x : Γ} (hx : w875373 x = 0) (n : ℕ) : w875373 (x ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero, ← WithZero.coe_one, w165922]; simp
  | succ n ih => rw [pow_succ]; exact w011316 ih hx

theorem w842979 {x y : Γ} (hx : w875373 x = 0) (hy : w875373 y = 0) : w875373 (max x y) = 0 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem w139478 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) : S.w579066 2 < 1 := by
  have := S.small
  simpa using this

theorem w565453 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) {g : F} {M : Γ} (hM : w875373 M = 0)
    (h : S.w d g ≤ M) : S.w579066 g ≤ M := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have w646646 : M ≠ 0 := fun h0 => hgd (le_antisymm (h0 ▸ h) zero_le)
  apply w901823 ((Valuation.ne_zero_iff _).2 hg) w646646 (S.w342915 g) hM
  rw [← S.size d g]
  exact w591046 hgd h

theorem w497405 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) {g : F} {M : Γ} (hM : w875373 M = 0)
    (h : M ≤ S.w d g) : M ≤ S.w579066 g := by
  by_cases w646646 : M = 0
  · rw [w646646]; exact zero_le
  have hg : g ≠ 0 := fun hg =>
    w646646 (le_antisymm (by rw [hg, Valuation.map_zero] at h; exact h) zero_le)
  apply w901823 w646646 ((Valuation.ne_zero_iff _).2 hg) hM (S.w342915 g)
  rw [← S.size d g]
  exact w591046 w646646 h

theorem w762359 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) {g : F} {M : Γ} (hM : w875373 M = 0)
    (h : S.w d g = M) : S.w579066 g = M :=
  le_antisymm (w565453 S d hM h.le) (w497405 S d hM h.ge)

theorem w793764 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) : S.w d 2 = S.w579066 2 := by
  have h := S.const d 2
  rw [map_ofNat] at h
  exact (w762359 S d h rfl).symm

theorem w842862 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    n746359 w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  simp [n746359, Fin.univ_succ, Finset.sup_insert, max_assoc]

theorem w196783 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w859662 w u 0 = (if w (u 1) < w (u 0) then u 1 else u 0) ∧
    w859662 w u 1 = (if w (u 1) < w (u 0) then u 0 else u 1) ∧
    w859662 w u 2 = (if w (u 3) < w (u 2) then u 3 else u 2) ∧
    w859662 w u 3 = (if w (u 3) < w (u 2) then u 2 else u 3) := by
  unfold w859662
  split_ifs <;> simp [swap_apply_of_ne_of_ne]

theorem w385781 {F : Type} (a : Fin 4 → F) :
    w023256 a 0 = a 2 ∧ w023256 a 1 = a 3 ∧ w023256 a 2 = a 0 ∧ w023256 a 3 = a 1 := by
  simp [w023256]

theorem w027096 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (w859662 w u 1) = max (w (u 0)) (w (u 1)) := by
  rw [(w196783 w u).2.1]
  split_ifs with h
  · exact (max_eq_left h.le).symm
  · exact (max_eq_right (not_lt.1 h)).symm

theorem w221712 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (w859662 w u 3) = max (w (u 2)) (w (u 3)) := by
  rw [(w196783 w u).2.2.2]
  split_ifs with h
  · exact (max_eq_left h.le).symm
  · exact (max_eq_right (not_lt.1 h)).symm

theorem w928153 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (w859662 w u 0) ≤ w (w859662 w u 1) := by
  obtain ⟨e0, e1, -, -⟩ := w196783 w u
  rw [e0, e1]
  split_ifs with h
  · exact h.le
  · exact not_lt.1 h

theorem w989164 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (w859662 w u 2) ≤ w (w859662 w u 3) := by
  obtain ⟨-, -, e2, w694113⟩ := w196783 w u
  rw [e2, w694113]
  split_ifs with h
  · exact h.le
  · exact not_lt.1 h

theorem w373498 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w859662 w u 0 + w859662 w u 1 = u 0 + u 1 ∧ w859662 w u 2 + w859662 w u 3 = u 2 + u 3 := by
  obtain ⟨e0, e1, e2, w694113⟩ := w196783 w u
  rw [e0, e1, e2, w694113]
  constructor <;> split_ifs <;> ring

theorem w071637 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (w713276 : ∀ i, u i ≠ 0) (i : Fin 4) : w859662 w u i ≠ 0 := by
  simp only [w859662, Function.comp]
  exact w713276 _

theorem w124796 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    n746359 w (w859662 w u) = max (w (w859662 w u 1)) (w (w859662 w u 3)) ∧
    n746359 w (w023256 (w859662 w u)) = max (w (w859662 w u 3)) (w (w859662 w u 1)) := by
  obtain ⟨a0, a1, a2, a3⟩ := w385781 (w859662 w u)
  rw [w842862, w842862, a0, a1, a2, a3,
    max_eq_right (w928153 w u), max_eq_right (w989164 w u)]
  exact ⟨rfl, rfl⟩

theorem w747815 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (u : Fin 4 → F) :
    S.w579066 (w859662 (S.w d) u 1) = max (S.w579066 (u 0)) (S.w579066 (u 1)) ∧
    S.w579066 (w859662 (S.w d) u 3) = max (S.w579066 (u 2)) (S.w579066 (u 3)) := by
  obtain ⟨-, e1, -, w694113⟩ := w196783 (S.w d) u
  rw [e1, w694113]
  constructor
  · split_ifs with h
    · exact (max_eq_left (w008768 S d h.le)).symm
    · exact (max_eq_right (w008768 S d (not_lt.1 h))).symm
  · split_ifs with h
    · exact (max_eq_left (w008768 S d h.le)).symm
    · exact (max_eq_right (w008768 S d (not_lt.1 h))).symm

theorem w860598 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    v407895 D (g / h) = v407895 D g - v407895 D h := by
  unfold v407895
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem w464675 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (a : Fin 4 → F) (L Θ : Γ)
    (w713276 : ∀ i, a i ≠ 0) (hL : L ≠ 0) (w270582 : w875373 L = 0) (h2 : Θ ≤ S.w579066 2)
    (h23 : S.w d (a 2) ≤ S.w d (a 3)) (hs : S.w d (a 0 + a 1) < n746359 (S.w d) a)
    (hH : w960669 D (S.w d) (S.δ d) a Θ) (w605702 : S.w d (lam D a) = L)
    (hdist : S.w d (a 0) ≠ S.w d (a 1)) (w039105 : S.w579066 (a 0) = S.w579066 (a 1)) :
    S.w579066 (v407895 D (a 0 / a 1)) < L := by
  have hsum : S.w d (a 0 + a 1) = max (S.w d (a 0)) (S.w d (a 1)) :=
    Valuation.map_add_of_distinct_val _ hdist
  have w491845 : S.w d (a 3) = n746359 (S.w d) a := by
    rw [w842862] at hs ⊢
    rw [hsum, max_eq_right h23] at hs
    rw [max_eq_right h23]
    rcases lt_max_iff.1 hs with h | h
    · exact absurd h (lt_irrefl _)
    · exact (max_eq_right h.le).symm
  obtain ⟨c1, -, w915672, -⟩ := hH w491845
  have w387345 := w139478 S
  have w650868 : Θ ≤ 1 := h2.trans w387345.le
  have hs0 : S.w d (a 1 / a 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (w713276 1) (w713276 3))
  have hb : S.w d (a 0 / a 1 * w563421 D a ^ 7) ≤ S.w d (2 ^ 7) := by
    refine w915672.trans (max_le ?_ ?_)
    · rw [map_pow, mul_div_assoc]
      refine (mul_le_mul_right ?_ _).trans (mul_one _).le
      rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero _ hs0)), one_mul]
      calc Θ ^ 4 = Θ ^ 3 * Θ := pow_succ _ _
        _ ≤ Θ ^ 3 * 1 := mul_le_mul_right w650868 _
        _ = Θ ^ 3 := mul_one _
        _ ≤ _ := pow_le_pow_left' c1 3
    · rw [map_pow, w793764]
      exact pow_le_pow_left' h2 7
  have h0 := w008768 S d hb
  have w740422 : S.w579066 (lam D a) = L := w762359 S d w270582 w605702
  have hq : S.w579066 (a 0 / a 1) = 1 := by
    rw [map_div₀, w039105, div_self ((Valuation.ne_zero_iff _).2 (w713276 1))]
  rw [map_mul, hq, one_mul, map_pow, map_pow, w563421, map_div₀, w740422] at h0
  have h7 := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 h0
  by_contra hc
  have h1 : 1 ≤ S.w579066 (v407895 D (a 0 / a 1)) / L := by
    rw [le_div_iff₀ (zero_lt_iff.2 hL), one_mul]
    exact not_lt.1 hc
  exact absurd (h1.trans h7) (not_le.2 w387345)

theorem w132814 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    v407895 D (g / h) = -v407895 D (h / g) := by
  rw [w860598 hg hh, w860598 hh hg]
  ring

theorem w719459 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (u : Fin 4 → F) (L Θ : Γ)
    (w713276 : ∀ i, u i ≠ 0) (hsum : u 2 + u 3 = -(u 0 + u 1)) (hL : L ≠ 0) (w270582 : w875373 L = 0)
    (h2 : Θ ≤ S.w579066 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    S.w579066 (v407895 D (w859662 S.w579066 u 1 / w859662 (S.w d) u 1)) < L ∧
      S.w579066 (v407895 D (w859662 S.w579066 u 3 / w859662 (S.w d) u 3)) < L := by
  obtain ⟨hl, hs, w954584, w627908⟩ := h1
  have w156631 := w071637 (S.w d) u w713276
  obtain ⟨hb01, w865380⟩ := w373498 (S.w d) u
  obtain ⟨hnb, hna⟩ := w124796 (S.w d) u
  have w247376 : n746359 (S.w d) u = max (S.w d (w859662 (S.w d) u 1)) (S.w d (w859662 (S.w d) u 3)) := by
    rw [w842862, w027096, w221712]
  obtain ⟨c0, c1, c2, w915672⟩ := w196783 S.w579066 u
  obtain ⟨e0, e1, e2, w694113⟩ := w196783 (S.w d) u
  obtain ⟨a0, a1, a2, a3⟩ := w385781 (w859662 (S.w d) u)
  have hom1 : v407895 D (1 : F) = 0 := by simp [v407895]
  have hpos : (0 : Γ) < L := zero_lt_iff.2 hL
  constructor
  · rw [c1, e1]
    by_cases h0 : S.w579066 (u 1) < S.w579066 (u 0) <;> by_cases hd : S.w d (u 1) < S.w d (u 0)
    · rw [if_pos h0, if_pos hd, div_self (w713276 0), hom1, Valuation.map_zero]; exact hpos
    · exact absurd (w008768 S d (not_lt.1 hd)) (not_le.2 h0)
    · rw [if_neg h0, if_pos hd]
      have ht := w464675 S d (w859662 (S.w d) u) L Θ w156631 hL w270582 h2
        (w989164 (S.w d) u) (by rw [hb01, hnb, ← w247376]; exact hs) w954584 hl
        (by rw [e0, e1, if_pos hd, if_pos hd]; exact hd.ne)
        (by rw [e0, e1, if_pos hd, if_pos hd]
            exact le_antisymm (w008768 S d hd.le) (not_lt.1 h0))
      rwa [e0, e1, if_pos hd, if_pos hd] at ht
    · rw [if_neg h0, if_neg hd, div_self (w713276 1), hom1, Valuation.map_zero]; exact hpos
  · rw [w915672, w694113]
    by_cases h0 : S.w579066 (u 3) < S.w579066 (u 2) <;> by_cases hd : S.w d (u 3) < S.w d (u 2)
    · rw [if_pos h0, if_pos hd, div_self (w713276 2), hom1, Valuation.map_zero]; exact hpos
    · exact absurd (w008768 S d (not_lt.1 hd)) (not_le.2 h0)
    · rw [if_neg h0, if_pos hd]
      have hane : ∀ i, w023256 (w859662 (S.w d) u) i ≠ 0 := by
        intro i
        fin_cases i
        · exact a0 ▸ w156631 2
        · exact a1 ▸ w156631 3
        · exact a2 ▸ w156631 0
        · exact a3 ▸ w156631 1
      have w605702 : S.w d (lam D (w023256 (w859662 (S.w d) u))) = L := by
        rw [← hl]
        simp only [lam]
        rw [a1, a3, w132814 (w156631 3) (w156631 1), Valuation.map_neg]
      have ht := w464675 S d (w023256 (w859662 (S.w d) u)) L Θ hane hL w270582 h2
        (by rw [a2, a3]; exact w928153 (S.w d) u)
        (by rw [a0, a1, w865380, hsum, Valuation.map_neg, hna, max_comm, ← w247376]; exact hs) w627908 w605702
        (by rw [a0, a1, e2, w694113, if_pos hd, if_pos hd]; exact hd.ne)
        (by rw [a0, a1, e2, w694113, if_pos hd, if_pos hd]
            exact le_antisymm (w008768 S d hd.le) (not_lt.1 h0))
      rwa [a0, a1, e2, w694113, if_pos hd, if_pos hd] at ht
    · rw [if_neg h0, if_neg hd, div_self (w713276 3), hom1, Valuation.map_zero]; exact hpos

theorem w756769 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (u : Fin 4 → F) (L Θ : Γ)
    (w713276 : ∀ i, u i ≠ 0) (hsum : u 2 + u 3 = -(u 0 + u 1)) (hL : L ≠ 0) (w270582 : w875373 L = 0)
    (h2 : Θ ≤ S.w579066 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    S.w579066 (lam D (w859662 S.w579066 u)) = L := by
  obtain ⟨hx, hy⟩ := w719459 S d u L Θ w713276 hsum hL w270582 h2 h1
  have hlb : S.w579066 (lam D (w859662 (S.w d) u)) = L := w762359 S d w270582 h1.1
  have w156631 := w071637 (S.w d) u w713276
  have w076920 := w071637 S.w579066 u w713276
  have key : lam D (w859662 S.w579066 u) = lam D (w859662 (S.w d) u) +
      (v407895 D (w859662 S.w579066 u 1 / w859662 (S.w d) u 1) - v407895 D (w859662 S.w579066 u 3 / w859662 (S.w d) u 3)) := by
    simp only [lam]
    rw [w860598 (w076920 1) (w076920 3), w860598 (w156631 1) (w156631 3),
      w860598 (w076920 1) (w156631 1), w860598 (w076920 3) (w156631 3)]
    ring
  rw [key, Valuation.map_add_eq_of_lt_left _ ?_, hlb]
  rw [hlb]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hx hy)

theorem w666954 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (x1 w862646 w223984 w501625 : F) (Θ : Γ)
    (w248932 : w875373 Θ = 0) (h2 : Θ ≤ S.w579066 2) (hx3 : w862646 ≠ 0) (e1 : S.w579066 x1 = S.w579066 w223984)
    (w694113 : S.w579066 w862646 = S.w579066 w501625) (hd : S.w d w501625 = max (S.w d w223984) (S.w d w501625) → Θ ≤ S.w d (w223984 / w501625))
    (hc : S.w579066 w862646 = max (S.w579066 x1) (S.w579066 w862646)) : Θ ≤ S.w579066 (x1 / w862646) := by
  rcases lt_or_ge (S.w d w501625) (S.w d w223984) with h | h
  · have h' := w008768 S d h.le
    have heq : S.w579066 x1 = S.w579066 w862646 :=
      le_antisymm ((le_max_left _ _).trans hc.ge) (by rw [e1, w694113]; exact h')
    rw [map_div₀, heq, div_self ((Valuation.ne_zero_iff _).2 hx3)]
    exact h2.trans (w139478 S).le
  · have := w497405 S d w248932 (hd (max_eq_right h).symm)
    rw [map_div₀, e1, w694113, ← map_div₀]
    exact this

theorem w592695 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (s r t x : F) (M : Γ)
    (hM : w875373 M = 0) (hd : S.w d (s / r) ^ 7 ≤ M) (hs : S.w579066 t = S.w579066 s) (hr : S.w579066 x = S.w579066 r) :
    S.w579066 (t / x) ^ 7 ≤ M := by
  rw [map_div₀, hs, hr, ← map_div₀, ← map_pow]
  exact w565453 S d hM (by rw [map_pow]; exact hd)

theorem w082655 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (u : Fin 4 → F) (L Θ : Γ)
    (w713276 : ∀ i, u i ≠ 0) (hsum : u 2 + u 3 = -(u 0 + u 1)) (w248932 : w875373 Θ = 0)
    (h2 : Θ ≤ S.w579066 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    ∀ b ∈ [w859662 S.w579066 u, w023256 (w859662 S.w579066 u)], S.w579066 (b 3) = n746359 S.w579066 b →
      Θ ≤ S.w579066 (b 1 / b 3) ∧ S.w579066 ((b 0 + b 1) / b 3) ^ 7 ≤ max (S.w579066 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  obtain ⟨-, -, w954584, w627908⟩ := h1
  have w076920 := w071637 S.w579066 u w713276
  obtain ⟨w413215, w571228⟩ := w373498 S.w579066 u
  obtain ⟨hb01, w865380⟩ := w373498 (S.w d) u
  obtain ⟨hnb, hna⟩ := w124796 (S.w d) u
  obtain ⟨hnc, hnca⟩ := w124796 S.w579066 u
  obtain ⟨a0, a1, a2, a3⟩ := w385781 (w859662 (S.w d) u)
  obtain ⟨w085608, f1, f2, w207706⟩ := w385781 (w859662 S.w579066 u)
  obtain ⟨g1, w731638⟩ := w747815 S d u
  have w456038 := w027096 S.w579066 u
  have w303567 := w221712 S.w579066 u
  have hM : w875373 (max (S.w579066 2 ^ 7 * Θ ^ 4) (Θ ^ 7)) = 0 :=
    w842979 (w011316 (w537015 (S.w342915 2) 7)
      (w537015 w248932 4)) (w537015 w248932 7)
  have h23 : S.w579066 (u 2 + u 3) = S.w579066 (u 0 + u 1) := by rw [hsum, Valuation.map_neg]
  have w247376 : n746359 S.w579066 u = max (S.w579066 (w859662 S.w579066 u 1)) (S.w579066 (w859662 S.w579066 u 3)) := by
    rw [w842862, w456038, w303567]
  have hD : ∃ s r : F, S.w579066 s = S.w579066 (u 0 + u 1) ∧ S.w579066 r = n746359 S.w579066 u ∧
      S.w d (s / r) ^ 7 ≤ max (S.w579066 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
    rw [← w793764 S d]
    rcases le_total (S.w d (w859662 (S.w d) u 1)) (S.w d (w859662 (S.w d) u 3)) with h | h
    · refine ⟨_, _, by rw [hb01], ?_, (w954584 (by rw [hnb, max_eq_right h])).2.1⟩
      have h' := w008768 S d h
      rw [w247376, w456038, w303567, ← g1, ← w731638, max_eq_right h']
    · refine ⟨_, _, by rw [a0, a1, w865380, h23], ?_, (w627908 (by rw [a3, hna, max_eq_right h])).2.1⟩
      have h' := w008768 S d h
      rw [a3, w247376, w456038, w303567, ← g1, ← w731638, max_eq_left h']
  obtain ⟨s, r, hs, hr, hsr⟩ := hD
  intro b hb w924906
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · refine ⟨?_, w592695 S d s r _ _ _ hM hsr (by rw [w413215, hs])
      (by rw [w924906, hr, hnc, w247376])⟩
    refine w666954 S d _ _ (w859662 (S.w d) u 1) (w859662 (S.w d) u 3) Θ w248932 h2 (w076920 3)
      (by rw [w456038, g1]) (by rw [w303567, w731638]) (fun h => (w954584 (by rw [hnb]; exact h)).1) (w924906.trans hnc)
  · refine ⟨?_, w592695 S d s r _ _ _ hM hsr (by rw [w085608, f1, w571228, h23, hs])
      (by rw [w924906, hr, hnca, w247376]; exact max_comm _ _)⟩
    rw [f1, w207706]
    refine w666954 S d _ _ (w859662 (S.w d) u 3) (w859662 (S.w d) u 1) Θ w248932 h2 (w076920 1)
      (by rw [w303567, w731638]) (by rw [w456038, g1])
      (fun h => by have := (w627908 (by rw [a3, hna]; exact h)).1; rwa [a1, a3] at this)
      (by have h := w924906.trans hnca; rwa [w207706] at h)

theorem w859056 : w176095 → w200138 → w608355 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, v081207 ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → w875373 L = 0 → Θ ≠ 0 → w875373 Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).w579066 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      (C.S y).w579066 (lam D (w859662 (C.S y).w579066 u)) = L ∧
      ∀ b ∈ [w859662 (C.S y).w579066 u, w023256 (w859662 (C.S y).w579066 u)], (C.S y).w579066 (b 3) = n746359 (C.S y).w579066 b →
        Θ ≤ (C.S y).w579066 (b 1 / b 3) ∧ (C.S y).w579066 ((b 0 + b 1) / b 3) ^ 7 ≤ max ((C.S y).w579066 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  intro hG hQ K F _ _ _ _ _ D u w871936 w552858 B hB C hx L Θ hL w270582 hΘ w248932 y d h2 h1
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have h := w871936.eq
    rw [Fin.sum_univ_four] at h
    linear_combination h
  exact ⟨w756769 (C.S y) d u L Θ w871936.ne hsum hL w270582 h2 h1,
    w082655 (C.S y) d u L Θ w871936.ne hsum w248932 h2 h1⟩

def w129313 : Γ →*₀ Γ :=
  WithZero.map'
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        apply ofLex.injective
        ext
        · rfl
        · simp }

theorem w491756 {γ : Γ} (h : γ ≠ 0) :
    w129313 γ =
      ((Multiplicative.ofAdd (toLex (w553964 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  conv_lhs => rw [← WithZero.coe_unzero h]
  unfold w129313 w553964
  rw [WithZero.map'_coe, dif_neg h]
  rfl

theorem w347349 : Monotone w129313 := by
  intro a b hab
  by_cases ha : a = 0
  · rw [ha, map_zero]; exact zero_le'
  have hb : b ≠ 0 := fun hb => ha (le_antisymm (hb ▸ hab) zero_le')
  have hl := w591046 ha hab
  rw [w491756 ha, w491756 hb, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases hl.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem w960667 {γ : Γ} (h : w875373 γ = 0) : w129313 γ = γ := by
  by_cases h0 : γ = 0
  · rw [h0, map_zero]
  rw [w491756 h0]
  unfold w553964
  unfold w875373 at h
  rw [dif_neg h0, neg_eq_zero] at h
  rw [dif_neg h0]
  conv_rhs => rw [← WithZero.coe_unzero h0]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · rfl
  · exact h.symm

theorem w511213 (a b : Γ) :
    w129313 (max a b) = max (w129313 a) (w129313 b) :=
  w347349.map_max

theorem w848943 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (g : F) :
    w129313 (S.w d g) = S.w579066 g := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero, Valuation.map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have h2 : S.w579066 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  rw [← w960667 (S.w342915 g), w491756 h1,
    w491756 h2, S.size]

theorem w463429 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    v407895 D (a / b) = (D a * b - a * D b) / (a * b) := by
  unfold v407895
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem w196951 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : v407895 D (b / a) = -v407895 D (a / b) := by
  rw [w463429 D hb ha, w463429 D ha hb]
  field_simp
  ring

theorem w012082 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : Fin 4 → F) (h1 : x 1 ≠ 0) (h3 : x 3 ≠ 0) :
    lam D (w023256 x) = -lam D x := by
  unfold lam
  exact w196951 D h1 h3

theorem w265096 {F : Type} (x : Fin 4 → F) : w023256 (w023256 x) = x := by
  funext i
  fin_cases i <;> rfl

theorem w075706 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w859662 w (w023256 u) = w023256 (w859662 w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [w859662, w023256, h1, h2, swap_apply_def]

theorem w665283 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    n746359 w v = max (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · have h : ∀ i, w (v i) ≤ n746359 w v := fun i =>
      Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

theorem w839880 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (v ∘ σ) = n746359 w v := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((v ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem w597107 {F : Type} [Field F] (w w' : Valuation F Γ) (v : Fin 4 → F) :
    n746359 w (w859662 w' v) = n746359 w v := by
  unfold w859662
  rw [← Equiv.Perm.coe_mul]
  exact w839880 w v _

theorem w772227 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    n746359 w (w023256 v) = n746359 w v := by
  rw [w665283, w665283]
  exact max_comm _ _

theorem w021388 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (h : ∀ i, v i ≠ 0) (i : Fin 4) : w859662 w v i ≠ 0 := by
  unfold w859662
  exact h _

theorem w471367 {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w a) : w b = w a := by
  have e : b = (a + b) + -a := by ring
  rw [e, Valuation.map_add_eq_of_lt_right w (by rwa [Valuation.map_neg]), Valuation.map_neg]

theorem w015464 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.w579066 g < S.w579066 h) : S.w d g < S.w d h := by
  by_contra hc
  exact absurd (w008768 S d (not_lt.1 hc)) (not_le.2 hgh)

theorem w193792 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (v : Fin 4 → F) (i : Fin 4)
    (h : S.w d (v i) = n746359 (S.w d) v) : S.w579066 (v i) = n746359 S.w579066 v := by
  apply le_antisymm (Finset.le_sup (f := fun i => S.w579066 (v i)) (Finset.mem_univ i))
  refine Finset.sup_le fun j _ => w008768 S d ?_
  rw [h]
  exact Finset.le_sup (f := fun i => S.w d (v i)) (Finset.mem_univ j)

theorem w349255 {A2 Θ X : Γ} (hΘ : Θ ≠ 0) (w155282 : Θ ≤ A2) (h2 : A2 < 1)
    (hX : Θ ≤ X) : max (A2 ^ 7 * Θ ^ 4 / X ^ 3) (Θ ^ 7) < 1 := by
  have w264404 : 0 < Θ := zero_lt_iff.2 hΘ
  have w650868 : Θ < 1 := lt_of_le_of_lt w155282 h2
  have w982313 : 0 < X ^ 3 := pow_pos (lt_of_lt_of_le w264404 hX) 3
  apply max_lt
  · rw [div_lt_one₀ w982313]
    have h7 : A2 ^ 7 ≤ 1 := pow_le_one₀ zero_le h2.le
    calc A2 ^ 7 * Θ ^ 4 = (A2 ^ 7 * Θ) * Θ ^ 3 := by rw [mul_assoc, ← pow_succ']
      _ < Θ ^ 3 := mul_lt_of_lt_one_left (pow_pos w264404 3)
          (lt_of_le_of_lt (mul_le_of_le_one_left zero_le h7) w650868)
      _ ≤ X ^ 3 := pow_le_pow_left₀ zero_le hX 3
  · exact pow_lt_one₀ zero_le w650868 (by norm_num)

theorem w532153 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (b : Fin 4 → F) (Θ : Γ)
    (w248932 : w875373 Θ = 0) (hH : w960669 D (S.w d) (S.δ d) b Θ) (w924906 : S.w d (b 3) = n746359 (S.w d) b) :
    Θ ≤ S.w579066 (b 1 / b 3) ∧ S.w579066 ((b 0 + b 1) / b 3) ^ 7 ≤ max (S.w579066 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
      S.w579066 (b 0 / b 1 * w563421 D b ^ 7) ≤ max (S.w579066 2 ^ 7 * Θ ^ 4 / S.w579066 (b 1 / b 3) ^ 3) (Θ ^ 7) := by
  obtain ⟨h1, h2, h3, -⟩ := hH w924906
  have hw := w848943 S d
  have w755122 := w960667 w248932
  refine ⟨?_, ?_, ?_⟩
  · have := w347349 h1
    rwa [w755122, hw] at this
  · have := w347349 h2
    simp only [w511213, map_div₀, map_mul, map_pow, hw, w755122] at this
    simpa only [map_mul, map_pow, map_div₀] using this
  · have := w347349 h3
    simp only [w511213, map_div₀, map_mul, map_pow, hw, w755122] at this
    simpa only [map_mul, map_pow, map_div₀] using this

theorem w439799 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b b' : Fin 4 → F) (h0 : b' 0 = b 1)
    (h1 : b' 1 = b 0) (h3 : b' 3 = b 3) (hb : ∀ i, b i ≠ 0) (w039105 : w (b 0) = w (b 1))
    (w605702 : lam D b' ≠ 0) {M : Γ} (hM : M < 1) (h : w (b' 0 / b' 1 * w563421 D b' ^ 7) ≤ M) :
    w (b 0 / b 1 * w563421 D b ^ 7) ≤ M := by
  unfold w563421 lam at *
  simp only [h0, h1, h3] at h w605702
  have hx : v407895 D (b 1 / b 0) = -v407895 D (b 0 / b 1) := w196951 D (hb 0) (hb 1)
  have hxy : v407895 D (b 0 / b 3) = v407895 D (b 0 / b 1) + v407895 D (b 1 / b 3) := by
    rw [w463429 D (hb 0) (hb 3), w463429 D (hb 0) (hb 1),
      w463429 D (hb 1) (hb 3)]
    have := hb 0
    have := hb 1
    have := hb 3
    field_simp
    ring
  rw [hx, hxy] at h
  rw [hxy] at w605702
  have hw01 : w (b 0 / b 1) = 1 := by
    rw [map_div₀, w039105, div_self ((Valuation.ne_zero_iff _).2 (hb 1))]
  have w117195 : w (b 1 / b 0) = 1 := by
    rw [map_div₀, w039105, div_self ((Valuation.ne_zero_iff _).2 (hb 1))]
  rw [map_mul, w117195, one_mul, map_pow] at h
  rw [map_mul, hw01, one_mul, map_pow]
  generalize v407895 D (b 0 / b 1) = x at h w605702 ⊢
  generalize v407895 D (b 1 / b 3) = y at h w605702 ⊢
  have hlt : w (-x / (x + y)) < 1 := by
    by_contra hc
    exact absurd (lt_of_le_of_lt (le_trans (one_le_pow₀ (not_lt.1 hc)) h) hM) (lt_irrefl _)
  have hpos : 0 < w (x + y) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 w605702)
  rw [map_div₀, Valuation.map_neg, div_lt_one₀ hpos] at hlt
  have hy : w y = w (x + y) := by
    have e : y = (x + y) + -x := by ring
    rw [e, Valuation.map_add_eq_of_lt_left w (by rwa [Valuation.map_neg])]
    congr 1
    ring
  have heq : w (x / y) = w (-x / (x + y)) := by
    rw [map_div₀, map_div₀, Valuation.map_neg, hy]
  rw [heq]
  exact h

theorem w508557 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (p q : F) (hp : p ≠ 0) (hq : q ≠ 0) (hr : -1 - q * (1 + p) ≠ 0)
    (w221092 : D q ≠ 0) :
    D (-1 - q * (1 + p)) / (-1 - q * (1 + p)) / -(D q / q) * (-1 - q * (1 + p)) =
      q * (1 + p) + q * p * (D p / p / (D q / q)) := by
  have hD : D (-1 - q * (1 + p)) = -(D q * (1 + p) + q * D p) := by
    simp only [map_sub, map_neg, Derivation.leibniz, Derivation.map_one_eq_zero, map_add,
      smul_eq_mul]
    ring
  rw [hD]
  generalize -1 - q * (1 + p) = r at hr ⊢
  field_simp

theorem w738605 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F)
    (hsum : v 0 + v 1 + v 2 + v 3 = 0) (w573381 : ∀ i, v i ≠ 0) (h0 : w (v 0) = w (v 3))
    (h1 : w (v 1) = w (v 3)) (h2 : w (v 2) = w (v 3)) {M : Γ}
    (hA : w (v 0 / v 1 * w563421 D v ^ 7) ≤ M) (hE : w ((v 0 + v 1) / v 3) ^ 7 ≤ M) :
    w (w023256 v 0 / w023256 v 1 * w563421 D (w023256 v) ^ 7) ≤ M := by
  have e0 : w023256 v 0 = v 2 := rfl
  have e1 : w023256 v 1 = v 3 := rfl
  have w694113 : w023256 v 3 = v 1 := rfl
  have w466624 : w (v 3) ≠ 0 := (Valuation.ne_zero_iff _).2 (w573381 3)
  have hw01 : w (v 0 / v 1) = 1 := by rw [map_div₀, h0, h1, div_self w466624]
  have w190093 : w (v 0 / v 3) = 1 := by rw [map_div₀, h0, div_self w466624]
  have w803544 : w (v 2 / v 3) = 1 := by rw [map_div₀, h2, div_self w466624]
  unfold w563421 lam at hA ⊢
  rw [e0, e1, w694113]
  rw [map_mul, hw01, one_mul, map_pow] at hA
  rw [map_mul, w803544, one_mul, map_pow]
  by_cases hl : v407895 D (v 1 / v 3) = 0
  · rw [w196951 D (w573381 1) (w573381 3), hl, neg_zero, div_zero, Valuation.map_zero,
      zero_pow (by norm_num)]
    exact zero_le
  have key : v407895 D (v 2 / v 3) / v407895 D (v 3 / v 1) * (v 2 / v 3) =
      (v 0 + v 1) / v 3 + v 0 / v 3 * (v407895 D (v 0 / v 1) / v407895 D (v 1 / v 3)) := by
    have := w573381 0
    have := w573381 1
    have := w573381 3
    have w291978 : v 2 = -(v 0 + v 1 + v 3) := by linear_combination hsum
    have hr : v 2 / v 3 = -1 - v 1 / v 3 * (1 + v 0 / v 1) := by
      rw [w291978]
      field_simp
      ring
    have he : (v 0 + v 1) / v 3 = v 1 / v 3 * (1 + v 0 / v 1) := by
      field_simp
      ring
    have w214862 : v 0 / v 3 = v 1 / v 3 * (v 0 / v 1) := by
      field_simp
    have hr0 : -1 - v 1 / v 3 * (1 + v 0 / v 1) ≠ 0 := hr ▸ div_ne_zero (w573381 2) (w573381 3)
    have w221092 : D (v 1 / v 3) ≠ 0 := fun h => hl (by unfold v407895; rw [h, zero_div])
    rw [w196951 D (w573381 1) (w573381 3), he, w214862]
    unfold v407895
    rw [hr]
    exact w508557 D _ _ (div_ne_zero (w573381 0) (w573381 1)) (div_ne_zero (w573381 1) (w573381 3)) hr0 w221092
  have hT : w (v407895 D (v 2 / v 3) / v407895 D (v 3 / v 1)) ≤
      max (w ((v 0 + v 1) / v 3)) (w (v407895 D (v 0 / v 1) / v407895 D (v 1 / v 3))) := by
    have := congrArg w key
    rw [map_mul, w803544, mul_one] at this
    rw [this]
    refine le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl ?_)
    rw [map_mul, w190093, one_mul]
  refine le_trans (pow_le_pow_left₀ zero_le hT 7) ?_
  rcases le_total (w ((v 0 + v 1) / v 3)) (w (v407895 D (v 0 / v 1) / v407895 D (v 1 / v 3))) with h | h
  · rw [max_eq_right h]; exact hA
  · rw [max_eq_left h]; exact hE

theorem w112929 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (u : Fin 4 → F) (Θ : Γ)
    (hsum : u 0 + u 1 + u 2 + u 3 = 0) (w713276 : ∀ i, u i ≠ 0) (hΘ : Θ ≠ 0) (w248932 : w875373 Θ = 0)
    (w155282 : Θ ≤ S.w579066 2) (hc : S.w579066 (u 0 + u 1) < n746359 S.w579066 u)
    (hd : S.w d (u 0 + u 1) < n746359 (S.w d) u) (w605702 : lam D (w859662 (S.w d) u) ≠ 0)
    (w119855 : w960669 D (S.w d) (S.δ d) (w859662 (S.w d) u) Θ)
    (w775326 : w960669 D (S.w d) (S.δ d) (w023256 (w859662 (S.w d) u)) Θ)
    (h3 : S.w579066 (w859662 S.w579066 u 3) = n746359 S.w579066 (w859662 S.w579066 u)) :
    S.w579066 (w859662 S.w579066 u 0 / w859662 S.w579066 u 1 * w563421 D (w859662 S.w579066 u) ^ 7) ≤
      max (S.w579066 2 ^ 7 * Θ ^ 4 / S.w579066 (w859662 S.w579066 u 1 / w859662 S.w579066 u 3) ^ 3) (Θ ^ 7) := by
  have h2 : S.w579066 2 < 1 := S.small
  have w221939 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have w816150 : S.w579066 (u 2 + u 3) < n746359 S.w579066 u := by rw [w221939, Valuation.map_neg]; exact hc
  have w738506 : S.w d (u 2 + u 3) < n746359 (S.w d) u := by rw [w221939, Valuation.map_neg]; exact hd
  rw [w597107] at h3
  have hn3 : ¬ S.w579066 (u 3) < S.w579066 (u 2) := by
    intro hlt
    have hs : w859662 S.w579066 u 3 = u 2 := by
      unfold w859662
      rw [if_pos hlt]
      split_ifs <;> simp [swap_apply_def]
    rw [hs] at h3
    have e : S.w579066 (u 2 + u 3) = S.w579066 (u 2) := Valuation.map_add_eq_of_lt_left _ hlt
    rw [e, h3] at w816150
    exact lt_irrefl _ w816150
  have w662963 : w859662 S.w579066 u 3 = u 3 := by
    unfold w859662
    rw [if_neg hn3]
    split_ifs <;> simp [swap_apply_def]
  rw [w662963] at h3
  have w485272 : S.w579066 (u 2) = S.w579066 (u 3) :=
    w471367 _ (by rw [add_comm, h3]; exact w816150)
  have hnz : ∀ (w : Valuation F Γ) i, w (u i) ≠ 0 := fun w i => (Valuation.ne_zero_iff _).2 (w713276 i)
  by_cases w999239 : S.w d (u 3) = n746359 (S.w d) u
  · have w185482 : S.w d (u 2) = S.w d (u 3) :=
      w471367 _ (by rw [add_comm, w999239]; exact w738506)
    have w529727 : ¬ S.w d (u 3) < S.w d (u 2) := by rw [w185482]; exact lt_irrefl _
    rcases lt_trichotomy (S.w579066 (u 0)) (S.w579066 (u 1)) with w254759 | w254759 | w254759
    · have hn : ¬ S.w579066 (u 1) < S.w579066 (u 0) := not_lt.2 w254759.le
      have hnd : ¬ S.w d (u 1) < S.w d (u 0) := not_lt.2 (w015464 S d w254759).le
      have hsA : w859662 S.w579066 u = u := by unfold w859662; rw [if_neg hn, if_neg hn3]; rfl
      have hsB : w859662 (S.w d) u = u := by unfold w859662; rw [if_neg hnd, if_neg w529727]; rfl
      rw [hsB] at w119855
      rw [hsA]
      exact (w532153 S d u Θ w248932 w119855 w999239).2.2
    · have hn : ¬ S.w579066 (u 1) < S.w579066 (u 0) := by rw [w254759]; exact lt_irrefl _
      have hsA : w859662 S.w579066 u = u := by unfold w859662; rw [if_neg hn, if_neg hn3]; rfl
      rw [hsA]
      by_cases hb : S.w d (u 1) < S.w d (u 0)
      · have hsB : w859662 (S.w d) u = u ∘ swap 0 1 :=     by unfold w859662; rw [if_pos hb, if_neg w529727]; rfl
        rw [hsB] at w119855 w605702
        have w924906 : S.w d ((u ∘ swap 0 1) 3) = n746359  (S.w d) (u ∘ swap 0 1) := by
          rw [w839880]
          simpa [swap_apply_def] using w999239
        obtain ⟨c1, -, w915672⟩ := w532153                 S d _ Θ w248932 w119855 w924906
        have hX : S.w579066 ((u ∘ swap 0 1) 1 / (u ∘ swap  0   1) 3) = S.w579066 (u 1 / u 3) := by
          simp only [Function.comp_apply, swap_apply_right,    map_div₀, w254759]
          rw [show swap (0 : Fin 4) 1 3 = 3 by decide]
        rw [hX] at c1 w915672
        exact w439799 D S.w579066 u (u ∘                   swap 0 1) (by simp) (by simp)
          (by simp [swap_apply_def]) w713276 w254759 w605702 (w349255 hΘ w155282 h2 c1) w915672
      · have hsB : w859662 (S.w d) u = u := by unfold      w859662; rw [if_neg hb, if_neg w529727]; rfl
        rw [hsB] at w119855
        exact (w532153 S d u Θ w248932          w119855             w999239).2.2
    · have w682478 : S.w d (u 1) < S.w d (u 0) := w015464 S d w254759
      have hsA : w859662 S.w579066 u = u ∘ swap 0 1 := by unfold w859662; rw [if_pos w254759, if_neg hn3]; rfl
      have hsB : w859662 (S.w d) u = u ∘ swap 0 1 := by unfold w859662; rw [if_pos w682478, if_neg w529727]; rfl
      rw [hsB] at w119855
      rw [hsA]
      have w924906 : S.w d ((u ∘ swap 0 1) 3) = n746359 (S.w d) (u ∘ swap 0 1) := by
        rw [w839880]
        simpa [swap_apply_def] using w999239
      exact (w532153 S d _ Θ w248932 w119855 w924906).2.2
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w d (u i))
    have hi' : S.w d (u i) = n746359 (S.w d) u := hi.symm
    have w871779 : S.w d (u 0) = n746359 (S.w d) u ∧ S.w d (u 1) = n746359 (S.w d) u := by
      fin_cases i
      · have h1 := w471367 (S.w d) (a := u 0) (b := u 1)
          (by simp only [Fin.zero_eta] at hi'; rw [hi']; exact hd)
        simp only [Fin.zero_eta] at hi'
        exact ⟨hi', h1.trans hi'⟩
      · have h1 := w471367 (S.w d) (a := u 1) (b := u 0)
          (by simp only [Fin.mk_one] at hi'; rw [add_comm, hi']; exact hd)
        simp only [Fin.mk_one] at hi'
        exact ⟨h1.trans hi', hi'⟩
      · have h1 := w471367 (S.w d) (a := u 2) (b := u 3)
          (by rw [show u 2 = u ⟨2, by norm_num⟩ from rfl, hi']; exact w738506)
        exact absurd (h1.trans hi') w999239
      · exact absurd hi' w999239
    have w671926 : S.w579066 (u 0) = n746359 S.w579066 u := w193792 S d u 0 w871779.1
    have hA1 : S.w579066 (u 1) = n746359 S.w579066 u := w193792 S d u 1 w871779.2
    have hn : ¬ S.w579066 (u 1) < S.w579066 (u 0) := by rw [w671926, hA1]; exact lt_irrefl _
    have hsA : w859662 S.w579066 u = u := by unfold w859662; rw [if_neg hn, if_neg hn3]; rfl
    rw [hsA]
    have hnA : n746359 S.w579066 u ≠ 0 := by rw [← h3]; exact hnz _ 3
    have w661713 : S.w579066 (u 3 / u 1) = 1 := by rw [map_div₀, h3, hA1, div_self hnA]
    have w508232 : S.w579066 (u 1 / u 3) = 1 := by rw [map_div₀, h3, hA1, div_self hnA]
    have w511238 : S.w579066 (u 2 / u 1) = 1 := by rw [map_div₀, w485272, h3, hA1, div_self hnA]
    have hnd : ¬ S.w d (u 1) < S.w d (u 0) := by rw [w871779.1, w871779.2]; exact lt_irrefl _
    have key : S.w579066 (w023256 u 0 / w023256 u 1 * w563421 D (w023256 u) ^ 7) ≤
        max (S.w579066 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
        S.w579066 ((u 2 + u 3) / u 1) ^ 7 ≤ max (S.w579066 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
      by_cases hb : S.w d (u 3) < S.w d (u 2)
      · have hsB : w859662 (S.w d) u = u ∘ swap 2 3 := by unfold w859662; rw [if_neg hnd, if_pos hb]; rfl
        rw [hsB] at w775326 w605702
        have w924906 : S.w d (w023256 (u ∘ swap 2 3) 3) = n746359 (S.w d) (w023256 (u ∘ swap 2 3)) := by
          rw [w772227, w839880]
          simpa [w023256, swap_apply_def] using w871779.2
        obtain ⟨c1, c2, w915672⟩ := w532153 S d            _ Θ w248932 w775326 w924906
        have e0 : w023256 (u ∘ swap 2 3) 0 = u 3 := by simp [w023256, swap_apply_def]
        have e1 : w023256 (u ∘ swap 2 3) 1 = u 2 := by simp [w023256, swap_apply_def]
        have w694113 : w023256 (u ∘ swap 2 3) 3 = u 1 := by simp [w023256, swap_apply_def]
        rw [e0, e1, w694113, w511238, one_pow, div_one] at w915672
        rw [e0, e1, w694113, add_comm] at c2
        refine ⟨?_, c2⟩
        have hl' : lam D (w023256 (u ∘ swap 2 3)) ≠ 0 :=   by
          rw [w012082 D _ (by simpa                        [swap_apply_def] using w713276 1)
            (by simpa [swap_apply_def] using w713276 2)]
          exact neg_ne_zero.2 w605702
        have hM : max (S.w579066 2 ^ 7 * Θ ^ 4) (Θ ^ 7) < 1 := by
          have := w349255 (X := 1) hΘ w155282              h2 (le_trans w155282 h2.le)
          rwa [one_pow, div_one] at this
        exact w439799 D S.w579066 (w023256 u) (w023256     (u ∘ swap 2 3))
          (by simp [w023256, swap_apply_def]) (by simp [w023256, swap_apply_def])
          (by simp [w023256, swap_apply_def]) (fun j =>    by fin_cases j <;> exact w713276 _)
          (by simpa [w023256] using w485272) hl' hM w915672
      · have hsB : w859662 (S.w d) u = u := by unfold w859662; rw [if_neg hnd, if_neg hb]; rfl
        rw [hsB] at w775326
        have w924906 : S.w d (w023256 u 3) = n746359 (S.w d) (w023256 u) := by
          rw [w772227]
          exact w871779.2
        obtain ⟨-, c2, w915672⟩ := w532153      S d _ Θ w248932 w775326 w924906
        have e1 : w023256 u 1 = u 3 := rfl
        have w694113 : w023256 u 3 = u 1 := rfl
        have e0 : w023256 u 0 = u 2 := rfl
        rw [e1, w694113, w661713, one_pow, div_one] at w915672
        rw [e0, e1, w694113] at c2
        exact ⟨w915672, c2⟩
    have w573381 := w738605 D S.w579066 (w023256 u)
      (by show u 2 + u 3 + u 0 + u 1 = 0; linear_combination hsum)
      (fun j => by fin_cases j <;> exact w713276 _)
      (show S.w579066 (u 2) = S.w579066 (u 1) by rw [w485272, h3, hA1])
      (show S.w579066 (u 3) = S.w579066 (u 1) by rw [h3, hA1])
      (show S.w579066 (u 0) = S.w579066 (u 1) by rw [w671926, hA1]) key.1 key.2
    rw [w265096] at w573381
    rw [w508232, one_pow, div_one]
    exact w573381

theorem w139170 : w176095 → w200138 → w608355 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, v081207 ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → w875373 L = 0 → Θ ≠ 0 → w875373 Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).w579066 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      ∀ b ∈ [w859662 (C.S y).w579066 u, w023256 (w859662 (C.S y).w579066 u)], (C.S y).w579066 (b 3) = n746359 (C.S y).w579066 b →
        (C.S y).w579066 (b 0 / b 1 * w563421 D b ^ 7) ≤ max ((C.S y).w579066 2 ^ 7 * Θ ^ 4 / (C.S y).w579066 (b 1 / b 3) ^ 3) (Θ ^ 7) := by
  intro hG hQ K F _ _ _ _ _ D u w871936 w552858 B hB C hx L Θ hL w270582 hΘ w248932 y d h2 h1
  have hE := w819268 hG hQ K F D u w871936 w552858 B hB C hx L Θ hL w270582 hΘ w248932 y d h2 h1
  obtain ⟨w546845, w223204, w119855, w775326⟩ := h1
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := w871936.eq
    rwa [Fin.sum_univ_four] at this
  have w713276 := w871936.ne
  have w605702 : lam D (w859662 ((C.S y).w d) u) ≠ 0 := fun h => hL (by rw [← w546845, h, Valuation.map_zero])
  intro b hb h3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact w112929 (C.S y) d u Θ hsum w713276 hΘ w248932 h2 hE.1 w223204 w605702 w119855 w775326 h3
  · have w221939 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    have hm := w112929 (C.S y) d                   (w023256 u) Θ
      (by show u 2 + u 3 + u 0 + u 1 = 0; linear_combination hsum)
      (fun j => by fin_cases j <;> exact w713276 _) hΘ w248932 h2
      (by
        show (C.S y).w579066 (u 2 + u 3) < _
        rw [w221939, Valuation.map_neg, w772227]
        exact hE.1)
      (by
        show (C.S y).w d (u 2 + u 3) < _
        rw [w221939, Valuation.map_neg, w772227]
        exact w223204)
      (by
        rw [w075706, w012082                       D _
          (w021388 _ u w713276 1) (w021388         _ u w713276 3)]
        exact neg_ne_zero.2 w605702)
      (by rw [w075706]; exact                      w775326)
      (by rw [w075706, w265096];                   exact w119855)
      (by rw [w075706]; exact                      h3)
    rw [w075706] at hm
    exact hm

theorem w915121 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : v090508 2 w δ) : δ 0 = 0 := by
  have h1 := h.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero] at h1
  have h2 : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff w).1 (le_antisymm h1 zero_le')
  linear_combination -h2

theorem w235976 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : v090508 2 w δ) : w (δ 1) ≤ w 2 := by
  have h1 := h.mul 1 1
  simp only [one_mul, map_one, mul_one] at h1
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg, Nat.cast_ofNat] at h1

theorem w388196 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : v090508 2 w δ) {x y z : F} (hs : x + y + z + 1 = 0) (hx : w x ≤ 1) (hy : w y ≤ 1)
    (hz : w z ≤ 1) : w (δ x + δ y + δ z) ≤ w 2 := by
  have h2 : ∀ a b : F, w a ≤ 1 → w b ≤ 1 → w (δ (a + b) - δ a - δ b) ≤ w 2 := fun a b ha hb => by
    have := h.add a b
    rw [Nat.cast_ofNat] at this
    exact this.trans (mul_le_of_le_one_right' (max_le ha hb))
  have hxy : w (x + y) ≤ 1 := (w.map_add x y).trans (max_le hx hy)
  have hxyz : w (x + y + z) ≤ 1 := (w.map_add _ z).trans (max_le hxy hz)
  have e1 := h2 _ _ hxyz (le_of_eq (map_one w))
  have e2 := h2 _ _ hxy hz
  have w694113 := h2 _ _ hx hy
  have w033666 := w235976 h
  rw [hs, w915121 h] at e1
  have key : δ x + δ y + δ z = -(0 - δ (x + y + z) - δ 1) - (δ (x + y + z) - δ (x + y) - δ z) -
      (δ (x + y) - δ x - δ y) - δ 1 := by ring
  rw [key]
  refine w.map_sub_le (w.map_sub_le (w.map_sub_le ?_ e2) w694113) w033666
  rw [Valuation.map_neg]; exact e1

theorem w329352 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    v407895 D (g * h) = v407895 D g + v407895 D h := by
  unfold v407895
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem w164805 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : v090508 2 w δ) {g1 g2 k : F}
    (h1 : g1 ≠ 0) (h2 : g2 ≠ 0) (hk : k ≠ 0) :
    w (symbol D δ (g1 * g2) k - symbol D δ g1 k - symbol D δ g2 k) ≤ w 2 * w (v407895 D k) := by
  have e : symbol D δ (g1 * g2) k - symbol D δ g1 k - symbol D δ g2 k =
      (δ (g1 * g2) - g1 * δ g2 - g2 * δ g1) / (g1 * g2) * v407895 D k := by
    unfold symbol v407895
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e, map_mul]
  refine mul_le_mul' ?_ le_rfl
  have hm := h.mul g1 g2
  rw [Nat.cast_ofNat] at hm
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (mul_ne_zero h1 h2)), map_mul]
  exact hm

theorem w966095 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : v090508 2 w δ) (k : F) :
    w (symbol D δ 1 k) ≤ w 2 * w (v407895 D k) := by
  have e : symbol D δ 1 k = δ 1 * v407895 D k := by
    unfold symbol v407895
    rw [Derivation.map_one_eq_zero]
    ring
  rw [e, map_mul]
  exact mul_le_mul' (w235976 h) le_rfl

theorem w938710 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g k : F) : symbol D δ g k = -symbol D δ k g := by
  unfold symbol
  rw [mul_comm k g]
  ring

theorem w115506 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : symbol D δ g g = 0 := by
  unfold symbol
  ring

theorem w876001 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (φ : F) (w503105 : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) {g k : F} (hg : g ≠ 0) (hk : k ≠ 0) :
    w (w403562 D δ' g k - w403562 D δ g k) ≤ max (w (v407895 D g)) (w (v407895 D k)) := by
  have h2 : (2 : F) ≠ 0 := fun h => w503105 (by rw [h, map_zero])
  have e : w403562 D δ' g k - w403562 D δ g k = ((δ' g - δ g - φ * D g) / g * v407895 D k -
      (δ' k - δ k - φ * D k) / k * v407895 D g) / 2 := by
    unfold w403562 symbol v407895; field_simp; ring
  have hq : ∀ x, x ≠ 0 → w ((δ' x - δ x - φ * D x) / x) ≤ w 2 := fun x hx => by
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 hx)]; exact hc x
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 w503105)]
  apply w.map_sub_le
  · rw [map_mul, mul_comm]; exact mul_le_mul' (le_max_right _ _) (hq g hg)
  · rw [map_mul, mul_comm]; exact mul_le_mul' (le_max_left _ _) (hq k hk)

theorem w609094 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (φ : F) (w503105 : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (v : Fin 4 → F) (w573381 : ∀ i, v i ≠ 0) :
    w (w721339 D δ' v - w721339 D δ v) ≤ max 1 (w (w563421 D v)) := by
  unfold w721339 w563421 lam
  by_cases hl : v407895 D (v 1 / v 3) = 0
  · simp [hl]
  have hp : 0 < w (v407895 D (v 1 / v 3)) := (Valuation.pos_iff w).2 hl
  rw [← sub_div, map_div₀, map_div₀, div_le_iff₀ hp]
  refine (w876001 D φ w503105 hc (div_ne_zero (w573381 0) (w573381 1))
    (div_ne_zero (w573381 1) (w573381 3))).trans (max_le ?_ ?_)
  · calc w (v407895 D (v 0 / v 1)) = w (v407895 D (v 0 / v 1)) / w (v407895 D (v 1 / v 3)) *
          w (v407895 D (v 1 / v 3)) := (div_mul_cancel₀ _ hp.ne').symm
      _ ≤ _ := mul_le_mul' (le_max_right _ _) le_rfl
  · calc w (v407895 D (v 1 / v 3)) = 1 * w (v407895 D (v 1 / v 3)) := (one_mul _).symm
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl

theorem w038267 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : v090508 2 w δ) (w503105 : w 2 ≠ 0)
    (v v' : Fin 4 → F) (w573381 : ∀ i, v i ≠ 0) (h0 : v' 0 = v 1) (h1 : v' 1 = v 0) (h3 : v' 3 = v 3)
    (ht : w (w563421 D v) < 1) : w (w721339 D δ v) ≤ max 1 (w (w721339 D δ v')) := by
  have h2 : (2 : F) ≠ 0 := fun h => w503105 (by rw [h, map_zero])
  have hg : v 0 / v 1 ≠ 0 := div_ne_zero (w573381 0) (w573381 1)
  have hk : v 1 / v 3 ≠ 0 := div_ne_zero (w573381 1) (w573381 3)
  have eg : v' 0 / v' 1 = (v 0 / v 1)⁻¹ := by rw [h0, h1, inv_div]
  have w568829 : v' 1 / v' 3 = v 0 / v 1 * (v 1 / v 3) := by
    rw [h1, h3, div_mul_div_comm, mul_comm (v 1) (v 3), mul_div_mul_right _ _ (w573381 1)]
  unfold w721339 lam at ⊢
  unfold w563421 lam at ht
  rw [eg, w568829]
  generalize v 0 / v 1 = g at hg ht ⊢
  generalize v 1 / v 3 = k at hk ht ⊢
  by_cases hl : v407895 D k = 0
  · simp [hl]
  have hp : 0 < w (v407895 D k) := (Valuation.pos_iff w).2 hl
  have hgk := w329352 D hg hk
  have w111155 : w (v407895 D g) < w (v407895 D k) := by
    rw [map_div₀, div_lt_one₀ hp] at ht; exact ht
  have w746130 : w (v407895 D (g * k)) = w (v407895 D k) := by
    rw [hgk]; exact w.map_add_eq_of_lt_right w111155
  have w385007 : v407895 D (g * k) ≠ 0 := by
    intro e; rw [e, map_zero] at w746130; exact hl ((Valuation.zero_iff w).1 w746130.symm)
  have A1 := w164805 D h (inv_ne_zero hg) hg (mul_ne_zero hg hk)
  have A2 := w966095 D h (g * k)
  have w800264 := w164805 D h hg hk hg
  rw [inv_mul_cancel₀ hg] at A1
  rw [w115506, w938710 D δ k g] at w800264
  have w038366 : w403562 D δ g k + w403562 D δ g⁻¹ (g * k) = (symbol D δ 1 (g * k) -
      (symbol D δ 1 (g * k) - symbol D δ g⁻¹ (g * k) - symbol D δ g (g * k)) +
      (symbol D δ (g * k) g - 0 - -symbol D δ g k)) / 2 := by
    unfold w403562
    rw [w938710 D δ g (g * k)]
    ring
  have hE : w (w403562 D δ g k + w403562 D δ g⁻¹ (g * k)) ≤ w (v407895 D k) := by
    rw [w038366, map_div₀, div_le_iff₀ (zero_lt_iff.2 w503105)]
    refine le_trans ?_ (le_of_eq (mul_comm (w 2) _))
    have hb : w 2 * w (v407895 D (g * k)) ≤ w 2 * w (v407895 D k) := by rw [w746130]
    have hc : w 2 * w (v407895 D g) ≤ w 2 * w (v407895 D k) := mul_le_mul' le_rfl w111155.le
    exact w.map_add_le (w.map_sub_le (A2.trans hb) (A1.trans hb)) (w800264.trans hc)
  have eq : w403562 D δ g k / v407895 D k = (w403562 D δ g k + w403562 D δ g⁻¹ (g * k)) / v407895 D k -
      w403562 D δ g⁻¹ (g * k) / v407895 D (g * k) * (v407895 D (g * k) / v407895 D k) := by
    field_simp; ring
  rw [eq]
  refine (w.map_sub _ _).trans (max_le_max ?_ ?_)
  · rw [map_div₀, div_le_one₀ hp]; exact hE
  · rw [map_mul, map_div₀ w (v407895 D (g * k)), w746130, div_self hp.ne', mul_one]

theorem w699042 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : v090508 2 w δ) (w503105 : w 2 ≠ 0)
    (v : Fin 4 → F) (w573381 : ∀ i, v i ≠ 0) (hs : v 0 + v 1 + v 2 + v 3 = 0)
    (he : ∀ i, w (v i) = w (v 3)) (ht : w (w563421 D v) ≤ 1) :
    w (w721339 D δ v) ≤ max 1 (w (w721339 D δ (w023256 v))) ∧
      w (w721339 D δ (w023256 v)) ≤ max 1 (w (w721339 D δ v)) := by
  have h2 : (2 : F) ≠ 0 := fun h => w503105 (by rw [h, map_zero])
  have w986238 : w721339 D δ (w023256 v) = w403562 D δ (v 2 / v 3) (v 3 / v 1) / v407895 D (v 3 / v 1) := rfl
  have e1 : v 3 / v 1 = (v 1 / v 3)⁻¹ := (inv_div _ _).symm
  have e0 : v 0 / v 1 = v 0 / v 3 * (v 1 / v 3)⁻¹ := by
    rw [inv_div, div_mul_div_comm, mul_comm (v 3) (v 1), mul_div_mul_right _ _ (w573381 3)]
  have hs' : v 0 / v 3 + v 1 / v 3 + v 2 / v 3 + 1 = 0 := by
    field_simp [w573381 3]; linear_combination hs
  have hw : ∀ i, w (v i / v 3) = 1 := fun i => by
    rw [map_div₀, he i, div_self ((Valuation.ne_zero_iff w).2 (w573381 3))]
  have hx0 : v 0 / v 3 ≠ 0 := div_ne_zero (w573381 0) (w573381 3)
  have hy0 : v 1 / v 3 ≠ 0 := div_ne_zero (w573381 1) (w573381 3)
  have w333658 : v 2 / v 3 ≠ 0 := div_ne_zero (w573381 2) (w573381 3)
  have hx1 := hw 0
  have hy1 := hw 1
  have w922698 := hw 2
  unfold w563421 lam at ht
  rw [w986238]
  unfold w721339 lam
  rw [e1, e0]
  rw [e0] at ht
  generalize v 0 / v 3 = x at hx0 hx1 hs' ht ⊢
  generalize v 1 / v 3 = y at hy0 hy1 hs' ht ⊢
  generalize v 2 / v 3 = z at w333658 w922698 hs' ht ⊢
  have w642795 : v407895 D y⁻¹ = -v407895 D y := by
    have := w329352 D hy0 (inv_ne_zero hy0)
    rw [mul_inv_cancel₀ hy0] at this
    have h1 : v407895 D 1 = 0 := by unfold v407895; rw [Derivation.map_one_eq_zero, zero_div]
    linear_combination -this + h1
  rw [w642795]
  by_cases hl : v407895 D y = 0
  · simp [hl]
  have hp : 0 < w (v407895 D y) := (Valuation.pos_iff w).2 hl
  have hD : D x + D y + D z = 0 := by
    have := congrArg D hs'
    rw [map_add, map_add, map_add, Derivation.map_one_eq_zero, map_zero] at this
    linear_combination this
  have hxy := w329352 D (mul_ne_zero hx0 (inv_ne_zero hy0)) hy0
  rw [inv_mul_cancel_right₀ hy0] at hxy
  have hwx : w (v407895 D x) ≤ w (v407895 D y) := by
    rw [hxy]
    refine w.map_add_le ?_ le_rfl
    rw [map_div₀, div_le_one₀ hp] at ht
    exact ht
  have hwz : w (v407895 D z) ≤ w (v407895 D y) := by
    have w337609 : v407895 D z = -(x * v407895 D x + y * v407895 D y) / z := by
      unfold v407895; field_simp; linear_combination hD
    rw [w337609, map_div₀, w922698, div_one, Valuation.map_neg]
    refine w.map_add_le ?_ ?_
    · rw [map_mul, hx1, one_mul]; exact hwx
    · rw [map_mul, hy1, one_mul]
  have w971503 := w164805 D h hx0 (inv_ne_zero hy0) hy0
  have w643057 := w164805 D h hy0 (inv_ne_zero hy0) hy0
  have w101995 := w164805 D h hy0 (inv_ne_zero hy0) w333658
  rw [mul_inv_cancel₀ hy0, w115506] at w643057
  rw [mul_inv_cancel₀ hy0] at w101995
  have S1 := w966095 D h y
  have w649985 := w966095 D h z
  have w529457 : x * symbol D δ x y + z * symbol D δ z y = (δ x + δ y + δ z) * v407895 D y := by
    have w252782 : D x = -D y - D z := by linear_combination hD
    unfold symbol v407895
    rw [w252782]
    field_simp
    ring
  have w503436 : w ((δ x + δ y + δ z) * v407895 D y) ≤ w 2 * w (v407895 D y) := by
    rw [map_mul]
    exact mul_le_mul' (w388196 h hs' hx1.le hy1.le w922698.le) le_rfl
  have w316332 : x * (w403562 D δ (x * y⁻¹) y / v407895 D y) + z * (w403562 D δ z y⁻¹ / -v407895 D y) =
      ((δ x + δ y + δ z) * v407895 D y + x * (symbol D δ (x * y⁻¹) y - symbol D δ x y -
        symbol D δ y⁻¹ y) + x * symbol D δ 1 y - x * (symbol D δ 1 y - 0 - symbol D δ y⁻¹ y) +
        z * symbol D δ 1 z - z * (symbol D δ 1 z - symbol D δ y z - symbol D δ y⁻¹ z)) /
        (2 * v407895 D y) := by
    rw [← w529457]
    unfold w403562
    rw [w938710 D δ z y⁻¹, w938710 D δ y z]
    field_simp
    ring
  have hR : w (x * (w403562 D δ (x * y⁻¹) y / v407895 D y) + z * (w403562 D δ z y⁻¹ / -v407895 D y)) ≤ 1 := by
    rw [w316332, map_div₀, div_le_one₀ (by rw [map_mul]; exact mul_pos (zero_lt_iff.2 w503105) hp),
      map_mul]
    have hb : w 2 * w (v407895 D z) ≤ w 2 * w (v407895 D y) := mul_le_mul' le_rfl hwz
    have hxm : ∀ t, w t ≤ w 2 * w (v407895 D y) → w (x * t) ≤ w 2 * w (v407895 D y) := fun t ht' => by
      rw [map_mul, hx1, one_mul]; exact ht'
    have w172296 : ∀ t, w t ≤ w 2 * w (v407895 D y) → w (z * t) ≤ w 2 * w (v407895 D y) := fun t ht' => by
      rw [map_mul, w922698, one_mul]; exact ht'
    refine w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_add_le (w.map_add_le w503436
      (hxm _ w971503)) (hxm _ S1)) (hxm _ w643057)) (w172296 _ (w649985.trans hb))) (w172296 _ (w101995.trans hb))
  constructor
  · have ex : w403562 D δ (x * y⁻¹) y / v407895 D y = x⁻¹ * ((x * (w403562 D δ (x * y⁻¹) y / v407895 D y) +
        z * (w403562 D δ z y⁻¹ / -v407895 D y)) - z * (w403562 D δ z y⁻¹ / -v407895 D y)) := by
      field_simp; ring
    rw [ex, map_mul, map_inv₀, hx1, inv_one, one_mul]
    refine (w.map_sub _ _).trans (max_le_max hR ?_)
    rw [map_mul, w922698, one_mul]
  · have w337609 : w403562 D δ z y⁻¹ / -v407895 D y = z⁻¹ * ((x * (w403562 D δ (x * y⁻¹) y / v407895 D y) +
        z * (w403562 D δ z y⁻¹ / -v407895 D y)) - x * (w403562 D δ (x * y⁻¹) y / v407895 D y)) := by
      field_simp; ring
    rw [w337609, map_mul, map_inv₀, w922698, inv_one, one_mul]
    refine (w.map_sub _ _).trans (max_le_max hR ?_)
    rw [map_mul, hx1, one_mul]

theorem w569940 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) : v407895 D g⁻¹ = -v407895 D g := by
  have := w329352 D hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg] at this
  have h1 : v407895 D 1 = 0 := by unfold v407895; rw [Derivation.map_one_eq_zero, zero_div]
  linear_combination -this + h1

theorem w861240 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (φ : F) (w503105 : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (v : Fin 4 → F) (w573381 : ∀ i, v i ≠ 0)
    (ht : w (w563421 D v) ≤ 1) (hd : w (w721339 D δ' v) ≤ 1) : w (w721339 D δ v) ≤ 1 := by
  have h1 := w609094 D φ w503105 hc v w573381
  rw [max_eq_left ht] at h1
  have e : w721339 D δ v = w721339 D δ' v - (w721339 D δ' v - w721339 D δ v) := by ring
  rw [e]
  exact w.map_sub_le hd h1

theorem w513362 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (h : v090508 2 w δ) (φ : F)
    (w503105 : w 2 ≠ 0) (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (v v' : Fin 4 → F)
    (w573381 : ∀ i, v i ≠ 0) (hv' : ∀ i, v' i ≠ 0) (h0 : v' 0 = v 1) (h1 : v' 1 = v 0)
    (h3 : v' 3 = v 3) (ht : w (w563421 D v) < 1) (hd : w (w721339 D δ' v') ≤ 1) : w (w721339 D δ v) ≤ 1 := by
  by_cases hl : v407895 D (v 1 / v 3) = 0
  · unfold w721339 lam; rw [hl, div_zero, map_zero]; exact zero_le'
  have hp : 0 < w (v407895 D (v 1 / v 3)) := (Valuation.pos_iff w).2 hl
  have hg : v 0 / v 1 ≠ 0 := div_ne_zero (w573381 0) (w573381 1)
  have hk : v 1 / v 3 ≠ 0 := div_ne_zero (w573381 1) (w573381 3)
  have w111155 : w (v407895 D (v 0 / v 1)) < w (v407895 D (v 1 / v 3)) := by
    unfold w563421 lam at ht; rw [map_div₀, div_lt_one₀ hp] at ht; exact ht
  have ht' : w (w563421 D v') ≤ 1 := by
    have eg : v' 0 / v' 1 = (v 0 / v 1)⁻¹ := by rw [h0, h1, inv_div]
    have w568829 : v' 1 / v' 3 = v 0 / v 1 * (v 1 / v 3) := by
      rw [h1, h3, div_mul_div_comm, mul_comm (v 1) (v 3), mul_div_mul_right _ _ (w573381 1)]
    unfold w563421 lam
    rw [eg, w568829, w569940 D hg, w329352 D hg hk, map_div₀,
      Valuation.map_neg, w.map_add_eq_of_lt_right w111155]
    exact (div_le_one₀ hp).2 w111155.le
  have hj' := w861240 D φ w503105 hc v' hv' ht' hd
  exact (w038267 D h w503105 v v' w573381 h0 h1 h3 ht).trans (max_le le_rfl hj')

theorem w028472 {a j w083718 t c : Γ} (hj : j ≤ max w083718 (max 1 t))
    (hA : a ^ 2 * w083718 ^ 14 ≤ c) (hT : a ^ 2 * t ^ 14 ≤ c) (ha : a ^ 2 ≤ c) :
    a ^ 2 * j ^ 14 ≤ c := by
  rcases le_max_iff.1 hj with h | h
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' h 14)).trans hA
  · rcases le_max_iff.1 h with h | h
    · exact (mul_le_mul' le_rfl (pow_le_one' h 14)).trans (by rw [mul_one]; exact ha)
    · exact (mul_le_mul' le_rfl (pow_le_pow_left' h 14)).trans hT

theorem w414840 {X s Θ two : Γ} (hX : X ≤ max (two ^ 7 * Θ ^ 4 / s ^ 3) (Θ ^ 7))
    (h1 : Θ ≤ s) (h2 : Θ ≤ two) (h0 : Θ ≠ 0) (h21 : two < 1) : X ^ 2 ≤ two ^ 7 := by
  have w650868 : Θ ≤ 1 := h2.trans h21.le
  have hs : 0 < s := lt_of_lt_of_le (zero_lt_iff.2 h0) h1
  have hA : two ^ 7 * Θ ^ 4 / s ^ 3 ≤ two ^ 7 := by
    rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 3 hs.ne'))]
    refine mul_le_mul' le_rfl ?_
    calc Θ ^ 4 = Θ ^ 3 * Θ := pow_succ _ _
      _ ≤ s ^ 3 * 1 := mul_le_mul' (pow_le_pow_left' h1 3) w650868
      _ = s ^ 3 := mul_one _
  have hX' : X ≤ two ^ 7 := hX.trans (max_le hA (pow_le_pow_left' h2 7))
  have w532894 : two ^ 7 ≤ 1 := pow_le_one' h21.le 7
  calc X ^ 2 = X * X := sq X
    _ ≤ two ^ 7 * 1 := mul_le_mul' hX' (hX'.trans w532894)
    _ = two ^ 7 := mul_one _

theorem w410818 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (δ : F → F) (v : Fin 4 → F)
    (h : S.w d ((v 0 / v 1) ^ 2 * w721339 D δ v ^ 14) ≤ max (S.w d 2 ^ 7) (S.w d (v 0 / v 1) ^ 2)) :
    S.w579066 ((v 0 / v 1) ^ 2 * w721339 D δ v ^ 14) ≤ max (S.w579066 2 ^ 7) (S.w579066 (v 0 / v 1) ^ 2) := by
  rcases le_max_iff.1 h with h | h
  · rw [← map_pow] at h
    exact le_max_of_le_left (by rw [← map_pow]; exact w008768 S d h)
  · rw [← map_pow] at h
    exact le_max_of_le_right (by rw [← map_pow]; exact w008768 S d h)

theorem w550611 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (δ : F → F) (v : Fin 4 → F)
    (hv1 : v 1 ≠ 0) (he : S.w579066 (v 0) = S.w579066 (v 1)) (h21 : S.w579066 2 < 1)
    (h : S.w d ((v 0 / v 1) ^ 2 * w721339 D δ v ^ 14) ≤ max (S.w d 2 ^ 7) (S.w d (v 0 / v 1) ^ 2)) :
    S.w579066 (w721339 D δ v) ≤ 1 := by
  have h' := w410818 S d δ v h
  have e1 : S.w579066 (v 0 / v 1) = 1 := by
    rw [map_div₀, he, div_self ((Valuation.ne_zero_iff _).2 hv1)]
  rw [map_mul, map_pow, map_pow, e1, one_pow, one_mul,
    max_eq_right (pow_le_one' h21.le 7)] at h'
  by_contra hc
  exact absurd h' (not_le.2 (one_lt_pow' (not_le.1 hc) (by norm_num)))

theorem w896804 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} (v : Fin 4 → F) {Θ : Γ} (hv1 : v 1 ≠ 0)
    (he : w (v 0) = w (v 1)) (h21 : w 2 < 1) (h1 : Θ ≤ w (v 1 / v 3)) (h2 : Θ ≤ w 2)
    (h0 : Θ ≠ 0) (hG : w (v 0 / v 1 * w563421 D v ^ 7) ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (v 1 / v 3) ^ 3) (Θ ^ 7)) : w (w563421 D v) < 1 := by
  have h := w414840 hG h1 h2 h0 h21
  have e1 : w (v 0 / v 1) = 1 := by
    rw [map_div₀, he, div_self ((Valuation.ne_zero_iff _).2 hv1)]
  rw [map_mul, map_pow, e1, one_mul, ← pow_mul] at h
  by_contra hc
  have h7 : (1 : Γ) ≤ w 2 ^ 7 := by
    calc (1 : Γ) = 1 ^ (7 * 2) := (one_pow _).symm
      _ ≤ w (w563421 D v) ^ (7 * 2) := pow_le_pow_left' (not_lt.1 hc) _
      _ ≤ _ := h
  exact absurd h7 (not_le.2 (pow_lt_one' h21 (by norm_num)))

theorem w080766 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (v : Fin 4 → F) (w573381 : ∀ i, v i ≠ 0)
    {Θ : Γ} (w503105 : S.w579066 2 ≠ 0) (h21 : S.w579066 2 < 1) (h1 : Θ ≤ S.w579066 (v 1 / v 3))
    (h2 : Θ ≤ S.w579066 2) (h0 : Θ ≠ 0)
    (hG : S.w579066 (v 0 / v 1 * w563421 D v ^ 7) ≤
      max (S.w579066 2 ^ 7 * Θ ^ 4 / S.w579066 (v 1 / v 3) ^ 3) (Θ ^ 7))
    (hd : S.w d ((v 0 / v 1) ^ 2 * w721339 D (S.δ d) v ^ 14) ≤
      max (S.w d 2 ^ 7) (S.w d (v 0 / v 1) ^ 2)) :
    S.w579066 ((v 0 / v 1) ^ 2 * w721339 D S.δ0 v ^ 14) ≤ max (S.w579066 2 ^ 7) (S.w579066 (v 0 / v 1) ^ 2) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.w579066 (S.δ d g - S.δ0 g - φ * D g) ≤ S.w579066 2 * S.w579066 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hA := w410818 S d (S.δ d) v hd
  have hT := w414840 hG h1 h2 h0 h21
  have hj := w609094 D φ w503105 hc v w573381
  have hj' : S.w579066 (w721339 D S.δ0 v) ≤ max (S.w579066 (w721339 D (S.δ d) v)) (max 1 (S.w579066 (w563421 D v))) := by
    have e : w721339 D S.δ0 v = w721339 D (S.δ d) v - (w721339 D (S.δ d) v - w721339 D S.δ0 v) := by ring
    rw [e]
    exact (S.w579066.map_sub _ _).trans (max_le_max le_rfl hj)
  rw [map_mul, map_pow, map_pow] at hA ⊢
  rw [map_mul, map_pow, mul_pow, ← pow_mul, show 7 * 2 = 14 from rfl] at hT
  exact w028472 hj' hA (hT.trans (le_max_left _ _)) (le_max_right _ _)

theorem w527600 {K F : Type} [Field F] {w : Valuation F Γ} [Field K]
    [Algebra K F] {D : Derivation K F F} {δ : F → F} (v : Fin 4 → F) (h : w (w721339 D δ v) ≤ 1) :
    w ((v 0 / v 1) ^ 2 * w721339 D δ v ^ 14) ≤ max (w 2 ^ 7) (w (v 0 / v 1) ^ 2) := by
  rw [map_mul, map_pow, map_pow]
  exact le_max_of_le_right ((mul_le_mul' le_rfl (pow_le_one' h 14)).trans_eq (mul_one _))

theorem w694820 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (f : Fin 4 → Fin 4) (hf : Function.Surjective f) : n746359 w (v ∘ f) = n746359 w v := by
  unfold n746359
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (v i))
    (Finset.mem_univ (f i))) (Finset.sup_le fun i _ => ?_)
  obtain ⟨j, rfl⟩ := hf i
  exact Finset.le_sup (f := fun j => w ((v ∘ f) j)) (Finset.mem_univ j)

theorem w605359 {F : Type} (v : Fin 4 → F) :
    w023256 v = v ∘ ![2, 3, 0, 1] := by
  funext i; fin_cases i <;> rfl

theorem w612820 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    n746359 w (w023256 v) = n746359 w v := by
  rw [w605359]
  exact w694820 w v _ (by decide)

theorem w645652 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (i : Fin 4) : w (v i) ≤ n746359 w v :=
  Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)

theorem w308986 {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w a) : w b = w a := by
  rcases lt_trichotomy (w b) (w a) with hl | he | hg
  · rw [w.map_add_eq_of_lt_left hl] at h; exact absurd h (lt_irrefl _)
  · exact he
  · rw [w.map_add_eq_of_lt_right hg] at h; exact absurd (h.trans hg) (lt_irrefl _)

theorem w256922 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.w579066 g < S.w579066 h) : S.w d g < S.w d h := by
  by_contra hc
  exact absurd (w008768 S d (not_lt.1 hc)) (not_le.2 hgh)

theorem w607185 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (w254759 : ¬ w (u 1) < w (u 0)) (h23 : ¬ w (u 3) < w (u 2)) : w859662 w u = u := by
  unfold w859662; rw [if_neg w254759, if_neg h23]; rfl

theorem w725742 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (w254759 : w (u 1) < w (u 0)) (h23 : ¬ w (u 3) < w (u 2)) : w859662 w u = u ∘ swap 0 1 := by
  unfold w859662; rw [if_pos w254759, if_neg h23]; rfl

theorem w594029 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (w254759 : ¬ w (u 1) < w (u 0)) (h23 : w (u 3) < w (u 2)) : w859662 w u = u ∘ swap 2 3 := by
  unfold w859662; rw [if_neg w254759, if_pos h23]; rfl

theorem w282414 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h23 : ¬ w (u 3) < w (u 2)) : w859662 w u 3 = u 3 := by
  unfold w859662; rw [if_neg h23]; split_ifs <;> rfl

theorem w463527 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h23 : w (u 3) < w (u 2)) : w859662 w u 3 = u 2 := by
  unfold w859662; rw [if_pos h23]; split_ifs <;> rfl

theorem w306072 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w859662 w (w023256 u) = w023256 (w859662 w u) := by
  have e0 : w023256 u 0 = u 2 := rfl
  have e1 : w023256 u 1 = u 3 := rfl
  have e2 : w023256 u 2 = u 0 := rfl
  have w694113 : w023256 u 3 = u 1 := rfl
  unfold w859662
  rw [e0, e1, e2, w694113]
  funext i
  split_ifs <;> fin_cases i <;> rfl

theorem w877436 {F : Type} (v : Fin 4 → F) : w023256 (w023256 v) = v := by
  funext i; fin_cases i <;> rfl

theorem w362180 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (hs : u 0 + u 1 + u 2 + u 3 = 0) (w503105 : S.w579066 2 ≠ 0) {Θ : Γ} (hΘ : Θ ≠ 0)
    (w155282 : Θ ≤ S.w579066 2) (hc0 : S.w579066 (u 2 + u 3) < n746359 S.w579066 u)
    (w682478 : S.w d (u 0 + u 1) < n746359 (S.w d) u) (w306270 : S.w d (u 2 + u 3) < n746359 (S.w d) u)
    (w830699 : w960669 D (S.w d) (S.δ d) (w859662 (S.w d) u) Θ)
    (w827339 : w960669 D (S.w d) (S.δ d) (w023256 (w859662 (S.w d) u)) Θ)
    (hG : ∀ b ∈ [w859662 S.w579066 u, w023256 (w859662 S.w579066 u)], S.w579066 (b 3) = n746359 S.w579066 b →
      S.w579066 (b 0 / b 1 * w563421 D b ^ 7) ≤ max (S.w579066 2 ^ 7 * Θ ^ 4 / S.w579066 (b 1 / b 3) ^ 3) (Θ ^ 7))
    (hF : ∀ b ∈ [w859662 S.w579066 u, w023256 (w859662 S.w579066 u)], S.w579066 (b 3) = n746359 S.w579066 b →
      Θ ≤ S.w579066 (b 1 / b 3))
    (w491845 : S.w579066 (w859662 S.w579066 u 3) = n746359 S.w579066 (w859662 S.w579066 u)) :
    S.w579066 ((w859662 S.w579066 u 0 / w859662 S.w579066 u 1) ^ 2 * w721339 D S.δ0 (w859662 S.w579066 u) ^ 14) ≤
      max (S.w579066 2 ^ 7) (S.w579066 (w859662 S.w579066 u 0 / w859662 S.w579066 u 1) ^ 2) := by
  have h21 : S.w579066 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.w579066 (S.δ d g - S.δ0 g - φ * D g) ≤ S.w579066 2 * S.w579066 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hap : v090508 2 S.w579066 S.δ0 := S.w121116
  have w568790 := hG _ (by simp) w491845
  have hFc := hF _ (by simp) w491845
  have w292498 := hG (w023256 (w859662 S.w579066 u)) (by simp)
  have hFa := hF (w023256 (w859662 S.w579066 u)) (by simp)
  have w479849 : ∀ a b : Fin 4, Function.Surjective (swap a b) := fun a b => (swap a b).surjective
  have w364004 : ¬ S.w579066 (u 3) < S.w579066 (u 2) := by
    intro hP
    rw [w463527 _ _ hP, w859662, w694820 _ _ _
      ((Equiv.surjective _).comp (Equiv.surjective _))] at w491845
    rw [S.w579066.map_add_eq_of_lt_left hP, w491845] at hc0
    exact lt_irrefl _ hc0
  have w300559 : S.w579066 (u 3) = n746359 S.w579066 u := by
    have := w491845
    rw [w282414 _ _ w364004, w859662, w694820 _ _ _
      ((Equiv.surjective _).comp (Equiv.surjective _))] at this
    exact this
  have w957186 : S.w579066 (u 2) = S.w579066 (u 3) := by
    apply w308986 S.w579066 (a := u 3)
    rw [add_comm, w300559]; exact hc0
  by_cases hfd : S.w d (u 3) = n746359 (S.w d) u
  ·
    have w682118 : S.w d (u 2) = S.w d (u 3) := by
      apply w308986 (S.w d) (a := u 3)
      rw [add_comm, hfd]; exact w306270
    have w556607 : ¬ S.w d (u 3) < S.w d (u 2) := by rw [w682118]; exact lt_irrefl _
    by_cases w848036 : S.w579066 (u 1) < S.w579066 (u 0)
    · have w790384 := w256922 S d w848036
      rw [w725742 _ _ w848036 w364004] at w568790 hFc ⊢
      rw [w725742 _ _ w790384 w556607] at w830699
      have hd := (w830699 (by
        rw [w694820 _ _ _ (w479849 0 1)]; exact hfd)).2.2.2.1
      exact w080766 S d _ (fun i => hu _) w503105 h21 hFc w155282 hΘ w568790 hd
    · rw [w607185 _ _ w848036 w364004] at w568790 hFc ⊢
      by_cases w790384 : S.w d (u 1) < S.w d (u 0)
      ·
        have he : S.w579066 (u 0) = S.w579066 (u 1) := by
          rcases lt_trichotomy (S.w579066 (u 0)) (S.w579066 (u 1)) with hl | he | hg
          · exact absurd (w256922 S d hl) (not_lt.2 w790384.le)
          · exact he
          · exact absurd hg w848036
        rw [w725742 _ _ w790384 w556607] at w830699
        have hd := (w830699 (by
          rw [w694820 _ _ _ (w479849 0 1)]; exact hfd)).2.2.2.1
        have hj := w550611 S d (S.δ d) (u ∘ swap 0 1) (hu _)
          (show S.w579066 (u 1) = S.w579066 (u 0) from he.symm) h21 hd
        have ht := w896804 u (hu 1) he h21 hFc w155282 hΘ w568790
        exact w527600 u (w513362 D hap φ w503105 hc u
          (u ∘ swap 0 1) hu (fun i => hu _) rfl rfl rfl ht hj)
      · rw [w607185 _ _ w790384 w556607] at w830699
        have hd := (w830699 hfd).2.2.2.1
        exact w080766 S d _ hu w503105 h21 hFc w155282 hΘ w568790 hd
  ·
    have w362640 : S.w d (u 0) = n746359 (S.w d) u ∧ S.w d (u 1) = n746359 (S.w d) u := by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => S.w d (u i))
      have hi' : n746359 (S.w d) u = S.w d (u i) := hi
      fin_cases i
      · have := w308986 (S.w d) (a := u 0) (b := u 1)
          (by rw [← show n746359 (S.w d) u = S.w d (u 0) from hi']; exact w682478)
        exact ⟨hi'.symm, this.trans hi'.symm⟩
      · have := w308986 (S.w d) (a := u 1) (b := u 0)
          (by rw [add_comm, ← show n746359 (S.w d) u = S.w d (u 1) from hi']; exact w682478)
        exact ⟨this.trans hi'.symm, hi'.symm⟩
      · have := w308986 (S.w d) (a := u 2) (b := u 3)
          (by rw [← show n746359 (S.w d) u = S.w d (u 2) from hi']; exact w306270)
        exact absurd (this.trans hi'.symm) hfd
      · exact absurd hi'.symm hfd
    have w362383 : ∀ i, S.w579066 (u i) = S.w579066 (u 3) := by
      have w771970 : ∀ j, S.w579066 (u j) ≤ S.w579066 (u 3) := fun j => w300559 ▸ w645652 _ _ j
      have w112245 : ∀ j, S.w d (u j) = n746359 (S.w d) u → S.w579066 (u j) = S.w579066 (u 3) := fun j hj =>
        le_antisymm (w771970 j) (w008768 S d
          (hj ▸ w645652 (S.w d) u 3))
      intro i; fin_cases i
      · exact w112245 0 w362640.1
      · exact w112245 1 w362640.2
      · exact w957186
      · rfl
    have w848036 : ¬ S.w579066 (u 1) < S.w579066 (u 0) := by
      rw [w362383 0, w362383 1]; exact lt_irrefl _
    have w790384 : ¬ S.w d (u 1) < S.w d (u 0) := by
      rw [w362640.1, w362640.2]; exact lt_irrefl _
    rw [w607185 _ _ w848036 w364004] at w568790 hFc w292498 hFa ⊢
    have w741467 : S.w579066 (w023256 u 3) = n746359 S.w579066 (w023256 u) := by
      rw [w612820, ← w300559]; exact w362383 1
    have w102386 := w292498 w741467
    have w206081 := hFa w741467
    have w762097 : S.w579066 (u 0) = S.w579066 (u 1) := (w362383 0).trans (w362383 1).symm
    have w630299 := w896804 (w023256 u) (hu 3) w957186 h21 w206081 w155282 hΘ w102386
    have htu := w896804 u (hu 1) w762097 h21 hFc w155282 hΘ w568790
    suffices w110581 : S.w579066 (w721339 D S.δ0 (w023256 u)) ≤ 1 by
      refine w527600 u ?_
      exact ((w699042 D hap w503105 u hu hs w362383 htu.le).1).trans (max_le le_rfl w110581)
    by_cases w556607 : S.w d (u 3) < S.w d (u 2)
    · rw [w594029 _ _ w790384 w556607] at w827339
      have hd := (w827339 (by
        rw [w612820, w694820 _ _ _ (w479849 2 3)]
        exact w362640.2)).2.2.2.1
      have hj := w550611 S d (S.δ d) (w023256 (u ∘ swap 2 3)) (hu _)
        (show S.w579066 (u 3) = S.w579066 (u 2) from w957186.symm) h21 hd
      exact w513362 D hap φ w503105 hc (w023256 u) (w023256 (u ∘ swap 2 3))
        (fun i => by
        rw [w605359]; exact hu _) (fun i => by
        rw [w605359]; exact hu _) rfl rfl rfl w630299 hj
    · rw [w607185 _ _ w790384 w556607] at w827339
      have hd := (w827339 (by rw [w612820]; exact w362640.2)).2.2.2.1
      have hj := w550611 S d (S.δ d) (w023256 u) (hu _)
        (show S.w579066 (u 2) = S.w579066 (u 3) from w957186) h21 hd
      exact w861240 D φ w503105 hc (w023256 u) (fun i => by
        rw [w605359]; exact hu _) w630299.le hj

theorem w074243 : w176095 → w200138 → w608355 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, v081207 ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → w875373 L = 0 → Θ ≠ 0 → w875373 Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).w579066 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      ∀ b ∈ [w859662 (C.S y).w579066 u, w023256 (w859662 (C.S y).w579066 u)], (C.S y).w579066 (b 3) = n746359 (C.S y).w579066 b →
        (C.S y).w579066 ((b 0 / b 1) ^ 2 * w721339 D (C.S y).δ0 b ^ 14) ≤ max ((C.S y).w579066 2 ^ 7) ((C.S y).w579066 (b 0 / b 1) ^ 2) := by
  intro w816495 hQ K F _ _ _ _ _ D u w871936 w552858 B hB C hx L Θ hL w270582 hΘ w248932 y d h2 h1 b hb h3
  have hE := w819268 w816495 hQ K F D u w871936 w552858 B hB C hx L Θ hL w270582 hΘ w248932 y d h2 h1
  have w653367 := w859056 w816495 hQ K F D u w871936 w552858 B hB C hx L Θ hL w270582 hΘ w248932 y d h2 h1
  have w633919 := w139170 w816495 hQ K F D u w871936 w552858 B hB C hx L Θ hL w270582 hΘ w248932 y d h2 h1
  obtain ⟨-, w682478, w119855, w775326⟩ := h1
  have hu := w871936.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by have := w871936.eq; rwa [Fin.sum_univ_four] at this
  have w279899 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have w503105 : (C.S y).w579066 2 ≠ 0 := (Valuation.ne_zero_iff _).2 w279899
  have w417024 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have hc0 : (C.S y).w579066 (u 2 + u 3) < n746359 (C.S y).w579066 u := by
    rw [w417024, Valuation.map_neg]; exact hE.1
  have w306270 : (C.S y).w d (u 2 + u 3) < n746359 ((C.S y).w d) u := by
    rw [w417024, Valuation.map_neg]; exact w682478
  have hF' := fun b hb h => (w653367.2 b hb h).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact w362180 (C.S y) d u hu hsum w503105 hΘ h2 hc0 w682478 w306270 w119855 w775326 w633919 hF' h3
  · have hua : ∀ i, w023256 u i ≠ 0 := fun i => by rw [w605359]; exact hu _
    have hsa : w023256 u 0 + w023256 u 1 + w023256 u 2 + w023256 u 3 = 0 := by
      show u 2 + u 3 + u 0 + u 1 = 0
      linear_combination hsum
    have w386836 : (C.S y).w579066 (w023256 u 2 + w023256 u 3) < n746359 (C.S y).w579066 (w023256 u) := by
      rw [w612820]; exact hE.1
    have w503802 : (C.S y).w d (w023256 u 0 + w023256 u 1) < n746359 ((C.S y).w d) (w023256 u) := by
      rw [w612820]; exact w306270
    have w253157 : (C.S y).w d (w023256 u 2 + w023256 u 3) < n746359 ((C.S y).w d) (w023256 u) := by
      rw [w612820]; exact w682478
    have hmem : ∀ b, b ∈ [w859662 (C.S y).w579066 (w023256 u), w023256 (w859662 (C.S y).w579066 (w023256 u))] →
        b ∈ [w859662 (C.S y).w579066 u, w023256 (w859662 (C.S y).w579066 u)] := by
      intro b hb
      rw [w306072, w877436] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
      exact hb.symm
    have := w362180 (C.S y) d (w023256 u) hua hsa w503105 hΘ h2 w386836 w503802 w253157
      (by rw [w306072]; exact w775326)
      (by rw [w306072, w877436]; exact w119855)
      (fun b hb => w633919 b (hmem b hb)) (fun b hb => hF' b (hmem b hb))
      (by rw [w306072]; exact h3)
    rwa [w306072] at this

theorem w012033 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (g : F) (h : w875373 (S.w d g) = 0) :
    S.w d g = S.w579066 g := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero, Valuation.map_zero]
  have h1 := (Valuation.ne_zero_iff (S.w d)).2 hg
  have h0 := (Valuation.ne_zero_iff S.w579066).2 hg
  exact le_antisymm (w901823 h1 h0 h (S.w342915 g) (S.size d g).le)
    (w901823 h0 h1 (S.w342915 g) h (S.size d g).ge)

theorem w555615 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) : S.w d 2 = S.w579066 2 := by
  apply w012033
  have h := S.const d 2
  rwa [map_ofNat] at h

theorem w502651 {x y : Γ} (hy : y ≠ 0) (h : w553964 x < w553964 y) : x < y := by
  by_contra hc
  exact absurd (w591046 hy (not_lt.1 hc)) (not_le.2 h)

theorem w484377 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.w579066 g < S.w579066 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at hgh
    exact not_lt_zero' hgh
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hh)
  apply w502651 ((Valuation.ne_zero_iff _).2 hh)
  rw [S.size, S.size]
  by_contra hc
  exact absurd (w901823 ((Valuation.ne_zero_iff _).2 hh)
    ((Valuation.ne_zero_iff _).2 hg) (S.w342915 h) (S.w342915 g) (not_lt.1 hc)) (not_le.2 hgh)

theorem w699676 {a b : Γ} (n : Γ) (h : a ≤ b) : a / n ≤ b / n := by
  rw [div_eq_inv_mul, div_eq_inv_mul]
  exact mul_le_mul_right h _

theorem w552140 {a b n : Γ} (hn : n ≠ 0) (h : a / n ≤ b / n) : a ≤ b := by
  have h' := mul_le_mul_right h n
  rwa [div_eq_inv_mul, div_eq_inv_mul, mul_inv_cancel_left₀ hn, mul_inv_cancel_left₀ hn] at h'

theorem w409629 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (u : Fin 4 → F) (hu : u 0 ≠ 0)
    (h : w439130.w559789.o153732 D S.w579066 u < w439130.w559789.f670928 D S.w579066 u) :
    w439130.w559789.o153732 D (S.w d) u < w439130.w559789.f670928 D (S.w d) u := by
  unfold w439130.w559789.f670928 at h ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.1 h
  have hn : n746359 (S.w d) u ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu))
    (Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 0))))
  have key : ∀ i j, w439130.w559789.pp D S.w579066 u i j < w439130.w559789.pp D S.w579066 u c.1 c.2 →
      w439130.w559789.pp D (S.w d) u i j < w439130.w559789.pp D (S.w d) u c.1 c.2 := by
    intro i j hij
    unfold w439130.w559789.pp at hij ⊢
    have h1 : S.w579066 (u i * u j * v407895 D (u i / u j) ^ 7) <
        S.w579066 (u c.1 * u c.2 * v407895 D (u c.1 / u c.2) ^ 7) := by
      by_contra hh
      exact absurd (w699676 (n746359 S.w579066 u ^ 2) (not_lt.1 hh)) (not_le.2 hij)
    have h2 := w484377 S d h1
    by_contra hle
    exact absurd (w552140 hn (not_lt.1 hle)) (not_le.2 h2)
  unfold w439130.w559789.o153732 at hc ⊢
  exact lt_of_lt_of_le (max_lt (key 0 1 (lt_of_le_of_lt (le_max_left _ _) hc))
    (key 2 3 (lt_of_le_of_lt (le_max_right _ _) hc)))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ c))

theorem w842586 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    w (lam D (w023256 b)) = w (lam D b) := by
  have key : ∀ g : F, D g⁻¹ / g⁻¹ = -(D g / g) := by
    intro g
    by_cases hg : g = 0
    · simp [hg]
    have h := D.leibniz g g⁻¹
    rw [mul_inv_cancel₀ hg, D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
    rw [div_inv_eq_mul, mul_comm, div_eq_inv_mul]
    linear_combination -h
  have e : w023256 b 1 / w023256 b 3 = (b 1 / b 3)⁻¹ := by
    rw [inv_div]
    simp [w023256]
  simp only [lam, v407895]
  rw [e, key, Valuation.map_neg]

theorem w947833 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [w859662 w u, w023256 (w859662 w u)], ∀ i, ∃ j, b i = u j := by
  intro b hb i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨_, rfl⟩
  · fin_cases i
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem w233577 {F : Type} [Field F] (w : Valuation F Γ)
    (u : Fin 4 → F) : ∃ b ∈ [w859662 w u, w023256 (w859662 w u)], w (b 3) = n746359 w b := by
  obtain ⟨i0, -, w802658⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun i => w (u i)
  have w694113 : w (w859662 w u 3) = max (w (u 2)) (w (u 3)) := by
    unfold w859662
    split_ifs with h1 h2 h2
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h2.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h2)]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h2.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h2)]
  have e1 : w (w859662 w u 1) = max (w (u 0)) (w (u 1)) := by
    unfold w859662
    split_ifs with h1 h2 h2
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h1.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h1.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h1)]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h1)]
  have full : ∀ b ∈ [w859662 w u, w023256 (w859662 w u)], w (u i0) ≤ w (b 3) → w (b 3) = n746359 w b := by
    intro b hb hle
    refine le_antisymm (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3)) ?_
    refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ := w947833 w u b hb i
    rw [hj]
    refine le_trans ?_ hle
    rw [← w802658]
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j)
  fin_cases i0
  · exact ⟨w023256 (w859662 w u), by simp, full _ (by simp) (by
      show w (u 0) ≤ w (w859662 w u 1)
      rw [e1]; exact le_max_left _ _)⟩
  · exact ⟨w023256 (w859662 w u), by simp, full _ (by simp) (by
      show w (u 1) ≤ w (w859662 w u 1)
      rw [e1]; exact le_max_right _ _)⟩
  · exact ⟨w859662 w u, by simp, full (w859662 w u) (by simp) (by
      show w (u 2) ≤ w (w859662 w u 3)
      rw [w694113]; exact le_max_left _ _)⟩
  · exact ⟨w859662 w u, by simp, full (w859662 w u) (by simp) (by
      show w (u 3) ≤ w (w859662 w u 3)
      rw [w694113]; exact le_max_right _ _)⟩

theorem w271404 : w176095 → w200138 → w608355 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, v081207 ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → w875373 L = 0 → Θ ≠ 0 → w875373 Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).w579066 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      ∀ b ∈ [w859662 (C.S y).w579066 u, w023256 (w859662 (C.S y).w579066 u)], (C.S y).w579066 (b 3) = n746359 (C.S y).w579066 b →
        if (C.S y).w579066 (b 0 + b 1) < (C.S y).w579066 (b 1) then
          (C.S y).w579066 (b 1 * w793085 D (C.S y).δ0 b / lam D b) ^ 2 = Θ * (C.S y).w579066 (b 1 / b 3)
        else (C.S y).w579066 (b 1 / b 3) = Θ := by
  intro hG hQ K F _ _ _ _ _ D u w871936 w552858 B hB C hx L Θ hL w270582 hΘ w248932 y d h2 h1 b hb h3
  have hE := w819268 hG hQ K F D u w871936 w552858 B hB C hx L Θ hL w270582 hΘ w248932 y d h2 h1
  have hF := w859056 hG hQ K F D u w871936 w552858 B hB C hx L Θ hL w270582 hΘ w248932 y d h2 h1
  have w626430 := w139170 hG hQ K F D u w871936 w552858 B hB C hx L Θ hL w270582 hΘ w248932 y d h2 h1
  obtain ⟨⟨q0, w190203⟩, hB0⟩ := w415805 hG hQ K F D u w871936 w552858 B hB C y
  have hC := (w819069 hG hQ K F D u w871936 w552858 B hB C y d).1
  have hA := w076096 hG hQ K F D u w871936 w552858 B hB C y d
  have w503105 := w555615 (C.S y) d
  obtain ⟨w546845, w649788, hHs, w627908⟩ := h1
  have w528665 : w439130.w559789.w492462 D ((C.S y).w d) ((C.S y).δ d) u = Θ ^ 28 * L ^ 98 := by
    have w922959 := w409629 (C.S y) d u (w871936.ne 0) hE.2
    have w961630 := w970867 hG K F D u w871936 ((C.S y).w d) ((C.S y).δ d) (C.q y d) Θ
      (w503105 ▸ (C.S y).small) ((C.S y).ap d) (C.frob y d) hC w922959 w649788 (w546845 ▸ hL) hΘ (w503105 ▸ h2)
      (by
        intro b' hb' w977972
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
        rcases hb' with rfl | rfl
        · exact ⟨(hHs w977972).1, (hHs w977972).2.1, (hHs w977972).2.2.1⟩
        · exact ⟨(w627908 w977972).1, (w627908 w977972).2.1, (w627908 w977972).2.2.1⟩)
    obtain ⟨b', hb', w977972⟩ := w233577 ((C.S y).w d) u
    have hH : w960669 D ((C.S y).w d) ((C.S y).δ d) b' Θ ∧ (C.S y).w d (lam D b') = L := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
      rcases hb' with rfl | rfl
      · exact ⟨hHs, w546845⟩
      · exact ⟨w627908, (w842586 D _ _).trans w546845⟩
    have hr := w961630 b' hb' w977972
    have h5 := (hH.1 w977972).2.2.2.2
    have hX : (C.S y).w d (b' 1 / b' 3) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hΘ) (hH.1 w977972).1)
    by_cases hc : (C.S y).w d (b' 0 + b' 1) < (C.S y).w d (b' 1)
    · rw [if_pos hc] at hr h5
      rw [hH.2, show ∀ z : Γ, z ^ 56 = (z ^ 2) ^ 28 from fun z => by rw [← pow_mul], h5,
        mul_pow] at hr
      apply mul_right_cancel₀ (pow_ne_zero 28 hX)
      rw [hr]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    · rw [if_neg hc] at hr h5
      rw [hr, h5, hH.2]
  have w966334 := w970867 hG K F D u w871936 (C.S y).w579066 (C.S y).δ0 q0 Θ (C.S y).small
    (C.S y).w121116 w190203 (hB0 q0 w190203).1 hE.2 hE.1 (hF.1 ▸ hL) hΘ h2
    (fun b hb h3 => ⟨(hF.2 b hb h3).1, (hF.2 b hb h3).2, w626430 b hb h3⟩)
  have w605702 : (C.S y).w579066 (lam D b) = L := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hF.1
    · exact (w842586 D _ _).trans hF.1
  have hr := w966334 b hb h3
  rw [← hA.1, w528665, w605702] at hr
  have w445175 : L ^ 98 ≠ 0 := pow_ne_zero 98 hL
  have w809874 : (28 : ℕ) ≠ 0 := by norm_num
  by_cases hc : (C.S y).w579066 (b 0 + b 1) < (C.S y).w579066 (b 1)
  · rw [if_pos hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' w809874).1 ?_
    apply mul_right_cancel₀ w445175
    rw [← pow_mul, mul_pow, ← hr]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  · rw [if_neg hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' w809874).1 ?_
    apply mul_right_cancel₀ w445175
    rw [← hr]

end w217165

theorem w217165 : w176095 → w200138 → w608355 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, v081207 ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → w875373 L = 0 → Θ ≠ 0 → w875373 Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).w579066 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      One D (C.S y).w579066 (C.S y).δ0 u L Θ := by
  intro hG hQ K F _ _ _ _ _ D u w871936 w552858 B hB C hx L Θ hL w270582 hΘ w248932 y d h2 h1
  have hE := w217165.w819268 hG hQ K F D u w871936 w552858 B hB C hx L Θ hL w270582 hΘ w248932 y d h2 h1
  have hF := w217165.w859056 hG hQ K F D u w871936 w552858 B hB C hx L Θ hL w270582 hΘ w248932 y d h2 h1
  have w626430 := w217165.w139170 hG hQ K F D u w871936 w552858 B hB C hx L Θ hL w270582 hΘ w248932 y d h2 h1
  have hH := w217165.w074243 hG hQ K F D u w871936 w552858 B hB C hx L Θ hL w270582 hΘ w248932 y d h2 h1
  have hI := w217165.w271404 hG hQ K F D u w871936 w552858 B hB C hx L Θ hL w270582 hΘ w248932 y d h2 h1
  have w264725 : ∀ b ∈ [w859662 (C.S y).w579066 u, w023256 (w859662 (C.S y).w579066 u)], w960669 D (C.S y).w579066 (C.S y).δ0 b Θ :=
    fun b hb h3 => ⟨(hF.2 b hb h3).1, (hF.2 b hb h3).2, w626430 b hb h3, hH b hb h3, hI b hb h3⟩
  exact ⟨hF.1, hE.1, w264725 _ (by simp), w264725 _ (by simp)⟩
theorem w827019 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : w553964 a = w553964 b)
    (ho : w875373 a = w875373 b) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

def w247807 {F : Type} [Field F] (w w' : Valuation F Γ) (T : Set F) (len : ℝ) : Prop :=
  ∀ g ∈ T, w875373 (w' g) = -w875373 (w g) ∧ w553964 (w' g) = w553964 (w g) - len * w875373 (w g) ∧ (w g ≤ 1 ↔ w' g ≤ 1)

theorem w683216 {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F} {len : ℝ}
    (h : w247807 w w' T len) {g : F} (hg : g ∈ T) (ho : w875373 (w g) = 0) :
    w' g = w g := by
  by_cases w586492 : g = 0
  · simp [w586492]
  obtain ⟨h1, h2, -⟩ := h g hg
  exact w827019 (by simpa using w586492) (by simpa using w586492) (by rw [h2, ho]; simp)
    (by rw [h1, ho]; simp)

theorem w643483 {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F} {len : ℝ}
    (h : w247807 w w' T len) {a b : F} (hb : b ≠ 0) (hab : a / b ∈ T) :
    w a ≤ w b ↔ w' a ≤ w' b := by
  have := (h _ hab).2.2
  rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.mpr (by simpa using hb)),
    div_le_one₀ (zero_lt_iff.mpr (by simpa using hb))] at this
  exact this

theorem w705904 {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F} {len : ℝ}
    (hT : w247807 w w' T len) {A w971503 w643057 : F} (h1 : w971503 ≠ 0) (h2 : w643057 ≠ 0)
    (hm : A ≠ 0 → A / w971503 ∈ T ∧ A / w643057 ∈ T) (h : w A ≤ max (w w971503) (w w643057)) :
    w' A ≤ max (w' w971503) (w' w643057) := by
  by_cases hA : A = 0
  · simp [hA]
  obtain ⟨m1, w066881⟩ := hm hA
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left ((w643483 hT h1 m1).mp h)
  · exact le_max_of_le_right ((w643483 hT h2 w066881).mp h)

theorem w549379 {F : Type} [Field F] (L : List F) {x : F} (hx : x ∈ L) :
    x = 0 ∨ x ∈ w111896 1 L := by
  right
  obtain ⟨i, rfl⟩ := List.get_of_mem hx
  refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
  · show |(if j = i then (1 : ℤ) else 0)| ≤ 1
    split_ifs <;> simp
  · rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp

theorem w267233 {F : Type} [Field F] {L : List F} {N M : ℕ} (h : N ≤ M) {a : F}
    (ha : a = 0 ∨ a ∈ w111896 N L) : a = 0 ∨ a ∈ w111896 M L := by
  rcases ha with ha | ⟨e, he, rfl⟩
  · exact Or.inl ha
  · exact Or.inr ⟨e, fun i => (he i).trans (by exact_mod_cast h), rfl⟩

theorem w176019 {F : Type} [Field F] {L : List F} {N M : ℕ} {a b : F}
    (ha : a = 0 ∨ a ∈ w111896 N L) (hb : b = 0 ∨ b ∈ w111896 M L) :
    a * b = 0 ∨ a * b ∈ w111896 (N + M) L := by
  by_cases a0 : a = 0
  · simp [a0]
  by_cases w277002 : b = 0
  · simp [w277002]
  right
  obtain ⟨e, he, rfl⟩ := ha.resolve_left a0
  obtain ⟨f, hf, rfl⟩ := hb.resolve_left w277002
  refine ⟨e + f, fun i => ?_, ?_⟩
  · push_cast; exact (abs_add_le _ _).trans (add_le_add (he i) (hf i))
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hz : L.get i = 0
  · have e0 : e i = 0 := by
      by_contra hc
      exact a0 (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, zero_zpow _ hc]))
    have w085608 : f i = 0 := by
      by_contra hc
      exact w277002 (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, zero_zpow _ hc]))
    simp [e0, w085608]
  · rw [Pi.add_apply, zpow_add₀ hz]

theorem w106612 {F : Type} [Field F] {L : List F} {N : ℕ} {a : F}
    (ha : a = 0 ∨ a ∈ w111896 N L) : a⁻¹ = 0 ∨ a⁻¹ ∈ w111896 N L := by
  rcases ha with ha | ⟨e, he, rfl⟩
  · simp [ha]
  · exact Or.inr ⟨-e, fun i => by simpa using he i, by simp [zpow_neg, Finset.prod_inv_distrib]⟩

theorem w823056 {F : Type} [Field F] {L : List F} {N M : ℕ} {a b : F}
    (ha : a = 0 ∨ a ∈ w111896 N L) (hb : b = 0 ∨ b ∈ w111896 M L) :
    a / b = 0 ∨ a / b ∈ w111896 (N + M) L := by
  rw [div_eq_mul_inv]; exact w176019 ha (w106612 hb)

theorem w628067 {F : Type} [Field F] {L : List F} {N : ℕ} {a : F}
    (ha : a = 0 ∨ a ∈ w111896 N L) (n : ℕ) : a ^ n = 0 ∨ a ^ n ∈ w111896 (n * N) L := by
  induction n with
  | zero => exact Or.inr ⟨0, by simp, by simp⟩
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul]; exact w176019 ih ha

theorem w434295 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {δ q : F → F} {u : Fin 4 → F} {N : ℕ} {x : F}
    (hx : x = 0 ∨ x ∈ w111896 N (w439130.w559789.w083519 D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => v139093 D δ q (u ∘ σ)))
    (hN : N ≤ 400) (x0 : x ≠ 0) : x ∈ w606219 D δ q u :=
  ((w267233 hN hx).resolve_left x0)

theorem w692094 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {δ q : F → F} {u : Fin 4 → F} {x : F} (hx : x ∈ w439130.w559789.w083519 D δ u) :
    x = 0 ∨ x ∈ w111896 1 (w439130.w559789.w083519 D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => v139093 D δ q (u ∘ σ)) :=
  w549379 _ (List.mem_append_left _ hx)

theorem w505528 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i j k : Fin 4) :
    (2 : F) ∈ w439130.w559789.w083519 D δ u ∧ u i ∈ w439130.w559789.w083519 D δ u ∧ u i + u j ∈ w439130.w559789.w083519 D δ u ∧
    v407895 D (u i / u j) ∈ w439130.w559789.w083519 D δ u ∧ w403562 D δ (u i / u k) (u j / u k) ∈ w439130.w559789.w083519 D δ u ∧
    w793085 D δ u ∈ w439130.w559789.w083519 D δ u := by
  have hA : ∀ x, x ∈ (List.finRange 4).flatMap (fun i => List.ofFn (fun j => u i + u j) ++
      List.ofFn (fun j => v407895 D (u i / u j)) ++ (List.finRange 4).flatMap fun j =>
        List.ofFn fun k => w403562 D δ (u i / u k) (u j / u k)) → x ∈ w439130.w559789.w083519 D δ u := fun x hx =>
    List.mem_append_left _ (List.mem_append_right _ hx)
  refine ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..)),
    List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_ofFn.mpr ⟨i, rfl⟩))), hA _ ?_, hA _ ?_, hA _ ?_, ?_⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_append_left _
      (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_append_left _
      (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_append_right _
      (List.mem_flatMap.mpr ⟨j, List.mem_finRange _, List.mem_ofFn.mpr ⟨k, rfl⟩⟩)⟩
  · refine List.mem_append_right _ (List.mem_ofFn.mpr ⟨0, ?_⟩)
    simp [w694462]

def w565273 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) : List F :=
  w439130.w559789.w083519 D δ u ++
    (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => v139093 D δ q (u ∘ σ)

theorem w288642 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g k : F} (w586492 : g ≠ 0) (w450000 : k ≠ 0) :
    w403562 D δ (g * k) k - w403562 D δ g k = (δ (g * k) - g * δ k - k * δ g) * D k / (g * k * k) / 2 := by
  simp only [w403562, symbol, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem w314661 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (w628094 : v090508 2 w δ) (h2 : (2 : F) ≠ 0)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) :
    w (w721339 D δ b - w403562 D δ (b 0 / b 3) (b 1 / b 3) / lam D b) ≤ 1 := by
  set g := b 0 / b 1
  set k := b 1 / b 3
  have w586492 : g ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have w450000 : k ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have hgk : b 0 / b 3 = g * k := by
    have := hb 1; have := hb 3; simp only [g, k]; field_simp
  have hl : lam D b = D k / k := rfl
  rw [w721339, hgk, ← sub_div, ← neg_sub, neg_div, Valuation.map_neg, w288642 D δ w586492 w450000, hl]
  by_cases hD : D k = 0
  · simp [hD]
  have e : (δ (g * k) - g * δ k - k * δ g) * D k / (g * k * k) / 2 / (D k / k) =
      (δ (g * k) - g * δ k - k * δ g) / (2 * (g * k)) := by field_simp
  rw [e, map_div₀, map_mul, map_mul]
  have w187560 : w 2 ≠ 0 := by simpa using h2
  have w814908 : w g ≠ 0 := by simpa using w586492
  have w788783 : w k ≠ 0 := by simpa using w450000
  rw [div_le_one₀ (zero_lt_iff.mpr (mul_ne_zero w187560 (mul_ne_zero w814908 w788783)))]
  exact w628094.mul g k

theorem w965475 {F : Type} [Field F] {w : Valuation F Γ} {x y r : F} {c : Γ}
    (hxy : w (x - y) ≤ 1) (h : w (r ^ 2 * x ^ 14) ≤ max c (w r ^ 2)) :
    w (r ^ 2 * y ^ 14) ≤ max c (w r ^ 2) := by
  by_cases hy : w y ≤ 1
  · simp only [map_mul, map_pow]
    exact le_max_of_le_right (mul_le_of_le_one_right' (pow_le_one' hy 14))
  · rw [not_le] at hy
    have e : w x = w y := by
      have := w.map_add_eq_of_lt_left (x := y) (y := x - y) (lt_of_le_of_lt hxy hy)
      rwa [add_sub_cancel] at this
    simp only [map_mul, map_pow] at h ⊢
    rwa [e] at h

theorem w535365 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) :
    v (b k) = n746359 v b ↔ ∀ i, v (b i) ≤ v (b k) := by
  constructor
  · intro h i; rw [h]; exact Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ i)
  · intro h
    exact le_antisymm (Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ k))
      (Finset.sup_le fun i _ => h i)

theorem w947043 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F}
    (hT : w247807 w w' (w606219 D δ q u) len) (hu : ∀ i, u i ≠ 0) :
    w859662 w' u = w859662 w u := by
  have key : ∀ i j, (w (u i) < w (u j) ↔ w' (u i) < w' (u j)) := fun i j => by
    rw [← not_le, ← not_le, w643483 hT (hu i) (w434295
      (w823056 (w692094 (w505528 D δ u j 0 0).2.1)
        (w692094 (w505528 D δ u i 0 0).2.1)) (by norm_num)
      (div_ne_zero (hu j) (hu i)))]
  simp only [w859662, key]

theorem w358262 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {Θ : Γ} (π : Perm (Fin 4))
    (hT : w247807 w w' (w606219 D δ q u) len) (w871936 : w439130.w559789.w897359 D u) (w739633 : (2 : F) ≠ 0)
    (w628094 : v090508 2 w δ) (w857388 : v090508 2 w' δ) (w248932 : w875373 Θ = 0)
    (hX : w (u (π 3)) = n746359 w (u ∘ π) → w960669 D w δ (u ∘ π) Θ → ∃ X : F,
      (X = 0 ∨ X ∈ w111896 8 (w565273 D δ q u)) ∧ X ≠ 0 ∧ w X = Θ ∧ (w' X = Θ →
      if w' (u (π 0) + u (π 1)) < w' (u (π 1)) then
        w' (u (π 1) * w793085 D δ (u ∘ π) / lam D (u ∘ π)) ^ 2 = Θ * w' (u (π 1) / u (π 3))
      else w' (u (π 1) / u (π 3)) = Θ))
    (h : w960669 D w δ (u ∘ π) Θ) : w960669 D w' δ (u ∘ π) Θ := by
  have hb : ∀ i, u (π i) ≠ 0 := fun i => w871936.ne _
  have w678417 : ∀ i, u (π i) = 0 ∨ u (π i) ∈ w111896 1 (w565273 D δ q u) := fun i =>
    w692094 (w505528 D δ u (π i) 0 0).2.1
  have w749787 : (2 : F) = 0 ∨ (2 : F) ∈ w111896 1 (w565273 D δ q u) :=
    w692094 (w505528 D δ u 0 0 0).1
  have w381933 : u (π 0) + u (π 1) = 0 ∨ u (π 0) + u (π 1) ∈ w111896 1 (w565273 D δ q u) :=
    w692094 (w505528 D δ u (π 0) (π 1) 0).2.2.1
  have w662849 : ∀ i j, v407895 D (u (π i) / u (π j)) = 0 ∨
      v407895 D (u (π i) / u (π j)) ∈ w111896 1 (w565273 D δ q u) := fun i j =>
    w692094 (w505528 D δ u (π i) (π j) 0).2.2.2.1
  have w260287 : w403562 D δ (u (π 0) / u (π 3)) (u (π 1) / u (π 3)) = 0 ∨
      w403562 D δ (u (π 0) / u (π 3)) (u (π 1) / u (π 3)) ∈ w111896 1 (w565273 D δ q u) :=
    w692094 (w505528 D δ u (π 0) (π 1) (π 3)).2.2.2.2.1
  simp only [w960669, Function.comp_apply] at h ⊢
  intro hP'
  have hP : w (u (π 3)) = n746359 w (u ∘ π) := by
    have e := (w535365 w' (u ∘ π) 3).mp hP'
    refine (w535365 w (u ∘ π) 3).mpr fun i => ?_
    exact (w643483 hT (hb 3) (w434295 (w823056 (w678417 i) (w678417 3))
      (by norm_num) (div_ne_zero (hb i) (hb 3)))).mpr (e i)
  obtain ⟨X, hXm, w214124, w244328, w888333⟩ := hX hP (by simpa only [w960669, Function.comp_apply] using h)
  obtain ⟨c1, c2, w915672, w905775, -⟩ := h hP
  have w383603 : X ∈ w606219 D δ q u := w434295 hXm (by norm_num) w214124
  have w640576 : w' X = Θ := (w683216 hT w383603 (w244328 ▸ w248932)).trans w244328
  have w603971 : u (π 1) / u (π 3) ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have w387822 := w823056 (w678417 1) (w678417 3)
  refine ⟨?_, ?_, ?_, ?_, w888333 w640576⟩
  · rw [← w640576]
    refine (w643483 hT w603971 (w434295 (w823056 hXm w387822) (by norm_num)
      (div_ne_zero w214124 w603971))).mp ?_
    rw [w244328]; exact c1
  · have w971503 : (2 : F) ^ 7 * X ^ 4 ≠ 0 := mul_ne_zero (pow_ne_zero _ w739633) (pow_ne_zero _ w214124)
    have w643057 : X ^ 7 ≠ 0 := pow_ne_zero _ w214124
    have w335606 := w628067 (w823056 w381933 (w678417 3)) 7
    have := w705904 hT (A := ((u (π 0) + u (π 1)) / u (π 3)) ^ 7) w971503 w643057
      (fun hA => ⟨w434295 (w823056 w335606 (w176019
        (w628067 w749787 7) (w628067 hXm 4))) (by norm_num) (div_ne_zero hA w971503),
        w434295 (w823056 w335606 (w628067 hXm 7)) (by norm_num)
          (div_ne_zero hA w643057)⟩)
      (by simpa only [map_pow, map_mul, w244328] using c2)
    simpa only [map_pow, map_mul, w640576] using this
  · have w971503 : (2 : F) ^ 7 * X ^ 4 / (u (π 1) / u (π 3)) ^ 3 ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero _ w739633) (pow_ne_zero _ w214124)) (pow_ne_zero _ w603971)
    have w643057 : X ^ 7 ≠ 0 := pow_ne_zero _ w214124
    have w954147 : w563421 D (u ∘ π) = 0 ∨ w563421 D (u ∘ π) ∈ w111896 2 (w565273 D δ q u) :=
      w823056 (w662849 0 1) (w662849 1 3)
    have w335606 := w176019 (w823056 (w678417 0) (w678417 1)) (w628067 w954147 7)
    have := w705904 hT (A := u (π 0) / u (π 1) * w563421 D (u ∘ π) ^ 7) w971503 w643057
      (fun hA => ⟨w434295 (w823056 w335606 (w823056 (w176019
        (w628067 w749787 7) (w628067 hXm 4)) (w628067 w387822 3)))
          (by norm_num) (div_ne_zero hA w971503),
        w434295 (w823056 w335606 (w628067 hXm 7)) (by norm_num)
          (div_ne_zero hA w643057)⟩)
      (by simpa only [map_pow, map_mul, map_div₀, w244328] using w915672)
    simpa only [map_pow, map_mul, map_div₀, w640576] using this
  · have e1 := w314661 D w628094 w739633 (u ∘ π) hb
    have w791086 := w314661 D w857388 w739633 (u ∘ π) hb
    simp only [Function.comp_apply] at e1 w791086
    set M := w403562 D δ (u (π 0) / u (π 3)) (u (π 1) / u (π 3)) / lam D (u ∘ π)
    have w935529 : M = 0 ∨ M ∈ w111896 2 (w565273 D δ q u) := w823056 w260287 (w662849 1 3)
    have w008060 := w965475 e1 w905775
    have w971503 : (2 : F) ^ 7 ≠ 0 := pow_ne_zero _ w739633
    have w643057 : (u (π 0) / u (π 1)) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero (hb 0) (hb 1))
    have w413010 := w628067 (w823056 (w678417 0) (w678417 1)) 2
    have w335606 := w176019 w413010 (w628067 w935529 14)
    have := w705904 hT (A := (u (π 0) / u (π 1)) ^ 2 * M ^ 14) w971503 w643057
      (fun hA => ⟨w434295 (w823056 w335606 (w628067 w749787 7)) (by norm_num)
          (div_ne_zero hA w971503),
        w434295 (w823056 w335606 w413010) (by norm_num) (div_ne_zero hA w643057)⟩)
      (by simpa only [map_pow] using w008060)
    refine w965475 (x := M) ?_ (by simpa only [map_pow] using this)
    rw [Valuation.map_sub_swap]; exact w791086

theorem w651071 {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w b) : w a = w b := by
  by_contra w713276
  rw [w.map_add_of_distinct_val w713276] at h
  exact absurd h (not_lt.mpr (le_max_right _ _))

theorem w250358 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (w871936 : w439130.w559789.w897359 D u) (w : Valuation F Γ)
    (hc : w (w859662 w u 0 + w859662 w u 1) < w (w859662 w u 1)) (hP : ∀ i, w (w859662 w u i) ≤ w (w859662 w u 3)) :
    w859662 w u = u := by
  have w417024 : u 2 + u 3 = -(u 0 + u 1) := by
    have := w871936.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  by_cases w254759 : w (u 1) < w (u 0)
  · have hc' : w (u 1 + u 0) < w (u 0) := by
      by_cases h23 : w (u 3) < w (u 2) <;> simpa [w859662, w254759, h23, swap_apply_of_ne_of_ne] using hc
    exact absurd (w651071 w hc') (ne_of_lt w254759)
  by_cases h23 : w (u 3) < w (u 2)
  · have hc' : w (u 0 + u 1) < w (u 1) := by simpa [w859662, w254759, h23, swap_apply_of_ne_of_ne] using hc
    have hP' : w (u 1) ≤ w (u 2) := by simpa [w859662, w254759, h23, swap_apply_of_ne_of_ne] using hP 1
    have e : w (u 2 + u 3) = w (u 2) := w.map_add_eq_of_lt_left h23
    rw [w417024, Valuation.map_neg] at e
    exact absurd (e ▸ hc') (not_lt.mpr hP')
  · simp [w859662, w254759, h23]

theorem w691580 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (w871936 : w439130.w559789.w897359 D u) (w : Valuation F Γ)
    (hc : w (w859662 w u 2 + w859662 w u 3) < w (w859662 w u 3)) (hP : ∀ i, w (w859662 w u i) ≤ w (w859662 w u 1)) :
    w859662 w u = u := by
  have w417024 : u 2 + u 3 = -(u 0 + u 1) := by
    have := w871936.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  by_cases h23 : w (u 3) < w (u 2)
  · have hc' : w (u 3 + u 2) < w (u 2) := by
      by_cases w254759 : w (u 1) < w (u 0) <;> simpa [w859662, w254759, h23, swap_apply_of_ne_of_ne] using hc
    exact absurd (w651071 w hc') (ne_of_lt h23)
  by_cases w254759 : w (u 1) < w (u 0)
  · have hc' : w (u 2 + u 3) < w (u 3) := by simpa [w859662, w254759, h23, swap_apply_of_ne_of_ne] using hc
    have hP' : w (u 3) ≤ w (u 0) := by simpa [w859662, w254759, h23, swap_apply_of_ne_of_ne] using hP 3
    have e : w (u 0 + u 1) = w (u 0) := w.map_add_eq_of_lt_left w254759
    rw [← neg_neg (u 0 + u 1), ← w417024, Valuation.map_neg] at e
    exact absurd (e ▸ hc') (not_lt.mpr hP')
  · simp [w859662, w254759, h23]

theorem w050764 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {Θ : Γ} (π : Perm (Fin 4))
    (hT : w247807 w w' (w606219 D δ q u) len) (w871936 : w439130.w559789.w897359 D u)
    (hn : ¬ w (u (π 0) + u (π 1)) < w (u (π 1))) (h5 : w (u (π 1) / u (π 3)) = Θ) :
    ∃ X : F, (X = 0 ∨ X ∈ w111896 8 (w565273 D δ q u)) ∧ X ≠ 0 ∧ w X = Θ ∧ (w' X = Θ →
      if w' (u (π 0) + u (π 1)) < w' (u (π 1)) then
        w' (u (π 1) * w793085 D δ (u ∘ π) / lam D (u ∘ π)) ^ 2 = Θ * w' (u (π 1) / u (π 3))
      else w' (u (π 1) / u (π 3)) = Θ) := by
  have hb : ∀ i, u (π i) ≠ 0 := fun i => w871936.ne _
  have w678417 : ∀ i, u (π i) = 0 ∨ u (π i) ∈ w111896 1 (w565273 D δ q u) := fun i =>
    w692094 (w505528 D δ u (π i) 0 0).2.1
  have w381933 : u (π 0) + u (π 1) = 0 ∨ u (π 0) + u (π 1) ∈ w111896 1 (w565273 D δ q u) :=
    w692094 (w505528 D δ u (π 0) (π 1) 0).2.2.1
  refine ⟨u (π 1) / u (π 3), w267233 (by norm_num) (w823056 (w678417 1) (w678417 3)),
    div_ne_zero (hb 1) (hb 3), h5, fun h' => ?_⟩
  have s0 : u (π 0) + u (π 1) ≠ 0 := w871936.off _ _ (π.injective.ne (by decide))
  have hn' : ¬ w' (u (π 0) + u (π 1)) < w' (u (π 1)) := by
    rw [not_lt] at hn ⊢
    exact (w643483 hT s0 (w434295 (w823056 (w678417 1) w381933) (by norm_num)
      (div_ne_zero (hb 1) s0))).mp hn
  rw [if_neg hn']; exact h'

theorem w844097 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {Θ : Γ}
    (hT : w247807 w w' (w606219 D δ q u) len) (w871936 : w439130.w559789.w897359 D u) (hΘ : Θ ≠ 0)
    (hc : w (u 0 + u 1) < w (u 1)) (h5 : w (u 1 * w793085 D δ u / lam D u) ^ 2 = Θ * w (u 1 / u 3)) :
    ∃ X : F, (X = 0 ∨ X ∈ w111896 8 (w565273 D δ q u)) ∧ X ≠ 0 ∧ w X = Θ ∧ (w' X = Θ →
      if w' (u 0 + u 1) < w' (u 1) then
        w' (u 1 * w793085 D δ u / lam D u) ^ 2 = Θ * w' (u 1 / u 3)
      else w' (u 1 / u 3) = Θ) := by
  have hb : ∀ i, u i ≠ 0 := w871936.ne
  have w678417 : ∀ i, u i = 0 ∨ u i ∈ w111896 1 (w565273 D δ q u) := fun i =>
    w692094 (w505528 D δ u i 0 0).2.1
  have w381933 : u 0 + u 1 = 0 ∨ u 0 + u 1 ∈ w111896 1 (w565273 D δ q u) :=
    w692094 (w505528 D δ u 0 1 0).2.2.1
  have w384322 : w793085 D δ u = 0 ∨ w793085 D δ u ∈ w111896 1 (w565273 D δ q u) :=
    w692094 (w505528 D δ u 0 0 0).2.2.2.2.2
  have w447730 : lam D u = 0 ∨ lam D u ∈ w111896 1 (w565273 D δ q u) :=
    w692094 (w505528 D δ u 1 3 0).2.2.2.1
  have w603971 : w (u 1 / u 3) ≠ 0 := by simpa using div_ne_zero (hb 1) (hb 3)
  have w914722 : w' (u 1 / u 3) ≠ 0 := by simpa using div_ne_zero (hb 1) (hb 3)
  have w167091 : w ((u 1 * w793085 D δ u / lam D u) ^ 2 / (u 1 / u 3)) = Θ := by
    rw [map_div₀, map_pow, h5, mul_div_assoc, div_self w603971, mul_one]
  refine ⟨(u 1 * w793085 D δ u / lam D u) ^ 2 / (u 1 / u 3), w823056 (w628067
    (w823056 (w176019 (w678417 1) w384322) w447730) 2) (w823056 (w678417 1) (w678417 3)),
    fun h0 => hΘ (by rw [← w167091, h0, map_zero]), w167091, fun h' => ?_⟩
  have s0 : u 0 + u 1 ≠ 0 := w871936.off 0 1 (by decide)
  have hc' : w' (u 0 + u 1) < w' (u 1) := by
    rw [← not_le] at hc ⊢
    rwa [← w643483 hT s0 (w434295 (w823056 (w678417 1) w381933) (by norm_num)
      (div_ne_zero (hb 1) s0))]
  rw [if_pos hc']
  rw [map_div₀, map_pow] at h'
  rw [← h', div_mul_cancel₀ _ w914722]

theorem w501152 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {L Θ : Γ}
    (hT : w247807 w w' (w606219 D δ q u) len) (w871936 : w439130.w559789.w897359 D u) (w739633 : (2 : F) ≠ 0)
    (w628094 : v090508 2 w δ) (w857388 : v090508 2 w' δ) (hL : L ≠ 0) (w270582 : w875373 L = 0) (hΘ : Θ ≠ 0)
    (w248932 : w875373 Θ = 0)
    (hopen : w859662 w u = u → w (u 1) = n746359 w u → w (u 2 + u 3) < w (u 3) →
      w960669 D w' δ (w023256 u) Θ)
    (h : One D w δ u L Θ) : One D w' δ u L Θ := by
  have hu := w871936.ne
  unfold w439130.w559789.One at h ⊢
  obtain ⟨w831488, hs, w119855, w775326⟩ := h
  have w066416 := w947043 hT hu
  rw [w066416]
  set π : Perm (Fin 4) := (if w (u 1) < w (u 0) then swap 0 1 else 1) *
    (if w (u 3) < w (u 2) then swap 2 3 else 1) with w340954
  have hπ : w859662 w u = u ∘ π := by simp only [w859662, w340954, Perm.coe_mul]
  have w678417 : ∀ i, u i = 0 ∨ u i ∈ w111896 1 (w565273 D δ q u) := fun i =>
    w692094 (w505528 D δ u i 0 0).2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hπ] at w831488 ⊢
    have w702372 : lam D (u ∘ π) ≠ 0 := fun h0 => hL (by rw [← w831488, h0, map_zero])
    have w681173 : lam D (u ∘ π) ∈ w606219 D δ q u := w434295 (x := lam D (u ∘ π))
      (w692094 (w505528 D δ u (π 1) (π 3) 0).2.2.2.1) (by norm_num) w702372
    exact (w683216 hT w681173 (by rw [w831488]; exact w270582)).trans w831488
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    have hs' : w (u 0 + u 1) < w (u k) := by unfold n746359 at hs; rwa [hk] at hs
    have s0 : u 0 + u 1 ≠ 0 := w871936.off 0 1 (by decide)
    have w381933 : u 0 + u 1 = 0 ∨ u 0 + u 1 ∈ w111896 1 (w565273 D δ q u) :=
      w692094 (w505528 D δ u 0 1 0).2.2.1
    have h' : w' (u 0 + u 1) < w' (u k) := by
      rw [← not_le] at hs' ⊢
      rwa [← w643483 hT s0 (w434295 (w823056 (w678417 k) w381933)
        (by norm_num) (div_ne_zero (hu k) s0))]
    exact lt_of_lt_of_le h' (Finset.le_sup (f := fun i => w' (u i)) (Finset.mem_univ k))
  · rw [hπ] at w119855 ⊢
    refine w358262 π hT w871936 w739633 w628094 w857388 w248932 (fun hP hh => ?_) w119855
    obtain ⟨-, -, -, -, w383179⟩ := hh hP
    simp only [Function.comp_apply] at w383179
    by_cases w500537 : w (u (π 0) + u (π 1)) < w (u (π 1))
    · rw [if_pos w500537] at w383179
      have e : w859662 w u = u := w250358 w871936 w (by rw [hπ]; exact w500537)
        (by rw [hπ]; exact (w535365 w (u ∘ π) 3).mp hP)
      have hu' : u ∘ π = u := hπ.symm.trans e
      have w070244 : ∀ i, u (π i) = u i := fun i => congrFun hu' i
      simp only [w070244, hu'] at w500537 w383179 ⊢
      exact w844097 hT w871936 hΘ w500537 w383179
    · rw [if_neg w500537] at w383179
      exact w050764 π hT w871936 w500537 w383179
  · set c : Perm (Fin 4) := swap 0 2 * swap 1 3 with w839225
    have hc0 : (π * c) 0 = π 2 := by simp [w839225, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hc1 : (π * c) 1 = π 3 := by simp [w839225, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have w009678 : (π * c) 2 = π 0 := by simp [w839225, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hc3 : (π * c) 3 = π 1 := by simp [w839225, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hc : w023256 (u ∘ π) = u ∘ ⇑(π * c) := by
      funext i; fin_cases i <;> simp [w023256, w839225, swap_apply_of_ne_of_ne]
    by_cases hO : w (w859662 w u 2 + w859662 w u 3) < w (w859662 w u 3) ∧
        ∀ i, w (w859662 w u i) ≤ w (w859662 w u 1)
    · have e := w691580 w871936 w hO.1 hO.2
      rw [e] at hO ⊢
      exact hopen e ((w535365 w u 1).mpr hO.2) hO.1
    · rw [hπ, hc] at w775326 ⊢
      refine w358262 (π * c) hT w871936 w739633 w628094 w857388 w248932 (fun hP hh => ?_) w775326
      obtain ⟨-, -, -, -, w383179⟩ := hh hP
      simp only [Function.comp_apply] at w383179
      have hP' := (w535365 w (u ∘ ⇑(π * c)) 3).mp hP
      simp only [Function.comp_apply, hc0, hc1, hc3] at hP' w383179 ⊢
      have w500537 : ¬ w (u (π 2) + u (π 3)) < w (u (π 3)) := by
        intro w500537
        apply hO
        rw [hπ]
        refine ⟨w500537, fun i => ?_⟩
        fin_cases i
        · exact hP' 2
        · exact hP' 3
        · exact hP' 0
        · exact hP' 1
      rw [if_neg w500537] at w383179
      have := w050764 (Θ := Θ) (w' := w') (π * c) hT w871936
        (by simpa only [hc0, hc1] using w500537) (by simpa only [hc1, hc3] using w383179)
      simpa only [hc0, hc1, hc3] using this

namespace w857672

theorem w077220 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (w871936 : w439130.w559789.w897359 D u) (w : Valuation F Γ) (δ : F → F) (Θ : Γ) (h2 : w 2 < 1)
    (w155282 : Θ ≤ w 2) (hl : w (lam D u) ≠ 0) (hP : w (u 1) = n746359 w u)
    (hc : w (u 2 + u 3) < w (u 3)) (h : w960669 D w δ (w023256 u) Θ) :
    w439130.w559789.o153732 D w u < w439130.w559789.f670928 D w u := by
  have hu : ∀ i, u i ≠ 0 := w871936.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := w871936.eq
    simpa [Fin.sum_univ_four] using this
  have hle : ∀ i, w (u i) ≤ w (u 1) := (w535365 w u 1).mp hP
  have h23 : w (u 2) = w (u 3) := w651071 w hc
  have hs : u 0 + u 1 = -(u 2 + u 3) := by linear_combination hsum
  have w254759 : w (u 0) = w (u 1) := by
    apply w651071 w
    rw [hs, Valuation.map_neg]
    exact lt_of_lt_of_le hc (hle 3)
  have hPa : w (w023256 u 3) = n746359 w (w023256 u) := by
    refine (w535365 w (w023256 u) 3).mpr fun i => ?_
    fin_cases i <;> simp [w023256, hle]
  obtain ⟨c1, -, w915672, -, -⟩ := h hPa
  have w306810 : Θ ≤ w (u 3 / u 1) := c1
  have w688658 : w (u 2 / u 3 * (v407895 D (u 2 / u 3) / v407895 D (u 3 / u 1)) ^ 7) ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (u 3 / u 1) ^ 3) (Θ ^ 7) := w915672
  set w525304 := v407895 D (u 2 / u 3) / v407895 D (u 3 / u 1) with htc
  have w605702 : lam D u ≠ 0 := fun h0 => hl (by rw [h0, map_zero])
  have w450548 : D (u 1 / u 3) ≠ 0 := by
    intro h0; apply w605702; simp [lam, v407895, h0]
  have w624499 : v407895 D (u 3 / u 1) = -lam D u := by
    have h1 := hu 1
    have h3 := hu 3
    have e1 : (u 1 / u 3) * (u 3 / u 1) = 1 := by field_simp
    have e2 := congrArg D e1
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at e2
    simp only [lam, v407895]
    field_simp
    field_simp at e2
    linear_combination e2
  have w117594 : v407895 D (u 2 / u 3) = -(w525304 * lam D u) := by
    rw [htc, w624499]; field_simp
  have h0 := hu 0
  have h1 := hu 1
  have h2' := hu 2
  have h3 := hu 3
  have w105040 : D (u 3 / u 1) = -(u 3 / u 1 * lam D u) := by
    have e : D (u 3 / u 1) = u 3 / u 1 * v407895 D (u 3 / u 1) := by simp only [v407895]; field_simp
    rw [w624499] at e
    linear_combination e
  have w706330 : D (u 2 / u 3) = -(u 2 / u 3 * (w525304 * lam D u)) := by
    have e : D (u 2 / u 3) = u 2 / u 3 * v407895 D (u 2 / u 3) := by simp only [v407895]; field_simp
    rw [w117594] at e
    linear_combination e
  set Z := (u 2 + u 3) / u 3 + u 2 / u 3 * w525304 with w512847
  have e0 : u 0 / u 1 = -1 - u 2 / u 3 * (u 3 / u 1) - u 3 / u 1 := by
    field_simp; linear_combination hsum
  have w244323 : D (u 0 / u 1) = u 3 / u 1 * lam D u * Z := by
    rw [e0, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, w105040, w706330, w512847]
    field_simp; ring
  have w101500 : v407895 D (u 0 / u 1) = u 3 / u 0 * lam D u * Z := by
    simp only [v407895]; rw [w244323]; field_simp
  have w401770 : 0 < w (u 3 / u 1) := by
    rw [zero_lt_iff]; simpa using div_ne_zero h3 h1
  have w653026 : w (u 3 / u 1) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr (by simpa using h1))]; exact hle 3
  have w710461 : w w525304 ^ 7 < 1 := by
    have e : w (u 2 / u 3 * w525304 ^ 7) = w w525304 ^ 7 := by
      rw [map_mul, map_div₀, h23, div_self (by simpa using h3), one_mul, map_pow]
    rw [e] at w688658
    refine lt_of_le_of_lt w688658 (max_lt ?_ ?_)
    · rw [mul_div_assoc]
      have hq : Θ ^ 4 / w (u 3 / u 1) ^ 3 ≤ 1 := by
        rw [div_le_one₀ (pow_pos w401770 3)]
        calc Θ ^ 4 ≤ w (u 3 / u 1) ^ 4 := pow_le_pow_left₀ zero_le w306810 4
          _ = w (u 3 / u 1) ^ 3 * w (u 3 / u 1) := pow_succ _ 3
          _ ≤ w (u 3 / u 1) ^ 3 * 1 := mul_le_mul_of_nonneg_left w653026 zero_le
          _ = _ := mul_one _
      calc w 2 ^ 7 * (Θ ^ 4 / w (u 3 / u 1) ^ 3) ≤ w 2 ^ 7 * 1 :=
            mul_le_mul_of_nonneg_left hq zero_le
        _ = w 2 ^ 7 := mul_one _
        _ < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le w155282 7) (pow_lt_one₀ zero_le h2 (by norm_num))
  have w149311 : w w525304 < 1 := by
    by_contra hh
    exact absurd w710461 (not_lt.mpr (one_le_pow₀ (not_lt.mp hh)))
  have w094430 : 0 < w (u 1 * u 3 * v407895 D (u 1 / u 3) ^ 7) / n746359 w u ^ 2 := by
    have hn : n746359 w u ≠ 0 := by rw [← hP]; simpa using h1
    have hp : u 1 * u 3 * v407895 D (u 1 / u 3) ^ 7 ≠ 0 := by
      have : v407895 D (u 1 / u 3) ≠ 0 := w605702
      exact mul_ne_zero (mul_ne_zero h1 h3) (pow_ne_zero _ this)
    rw [zero_lt_iff]
    exact div_ne_zero (by simpa using hp) (pow_ne_zero _ hn)
  have w417024 : u 2 * u 3 * v407895 D (u 2 / u 3) ^ 7 =
      (u 1 * u 3 * v407895 D (u 1 / u 3) ^ 7) * (-(u 2 / u 1) * w525304 ^ 7) := by
    rw [w117594]; simp only [lam]; field_simp
  have w939455 : w (-(u 2 / u 1) * w525304 ^ 7) < 1 := by
    rw [map_mul, Valuation.map_neg, map_div₀, h23, map_pow]
    calc w (u 3) / w (u 1) * w w525304 ^ 7 ≤ 1 * w w525304 ^ 7 :=
          mul_le_mul_of_nonneg_right (by rw [← map_div₀]; exact w653026) zero_le
      _ = w w525304 ^ 7 := one_mul _
      _ < 1 := w710461
  have w959590 : pp D w u 2 3 < pp D w u 1 3 := by
    unfold pp
    rw [w417024, map_mul, mul_div_right_comm]
    exact mul_lt_of_lt_one_right w094430 w939455
  have w704676 : u 0 * u 1 * v407895 D (u 0 / u 1) ^ 7 =
      (u 1 * u 3 * v407895 D (u 1 / u 3) ^ 7) * ((u 3 / u 0) ^ 6 * Z ^ 7) := by
    rw [w101500]; simp only [lam]; field_simp
  have w539138 : w Z < 1 := by
    calc w Z ≤ max (w ((u 2 + u 3) / u 3)) (w (u 2 / u 3 * w525304)) := Valuation.map_add _ _ _
      _ < 1 := by
        refine max_lt ?_ ?_
        · rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (by simpa using h3))]; exact hc
        · rw [map_mul, map_div₀, h23, div_self (by simpa using h3), one_mul]; exact w149311
  have w111874 : w ((u 3 / u 0) ^ 6 * Z ^ 7) < 1 := by
    rw [map_mul, map_pow, map_pow]
    have : w (u 3 / u 0) ≤ 1 := by rw [map_div₀, w254759, ← map_div₀]; exact w653026
    calc w (u 3 / u 0) ^ 6 * w Z ^ 7 ≤ 1 * w Z ^ 7 :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le this) zero_le
      _ = w Z ^ 7 := one_mul _
      _ < 1 := pow_lt_one₀ zero_le w539138 (by norm_num)
  have w248954 : pp D w u 0 1 < pp D w u 1 3 := by
    unfold pp
    rw [w704676, map_mul, mul_div_right_comm]
    exact mul_lt_of_lt_one_right w094430 w111874
  unfold w439130.w559789.o153732 w439130.w559789.f670928
  exact lt_of_lt_of_le (max_lt w248954 w959590)
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3)))

theorem w532641 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have w739633 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have hs : S.w579066 (2 : F) < 1 := by simpa using S.small
  have e : S.w d 2 = S.w579066 2 := by
    apply w827019 ((Valuation.ne_zero_iff _).mpr w739633)
      ((Valuation.ne_zero_iff _).mpr w739633) (S.size d 2)
    rw [S.w342915]
    simpa [map_ofNat] using S.const d 2
  rw [e]
  exact hs

theorem w591035 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h : w439130.w559789.w897359 D u) (π : Perm (Fin 4)) :
    w439130.w559789.w897359 D (u ∘ π) where
  eq := by rw [← h.eq]; exact Equiv.sum_comp π u
  ne i := h.ne (π i)
  off i j hij := h.off (π i) (π j) (π.injective.ne hij)
  w727026 := by
    obtain ⟨i, j, hij⟩ := h.w727026
    exact ⟨π.symm i, π.symm j, by simpa using hij⟩

theorem w683558 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (E E' : F) :
    w439130.w559789.v885041 w v E ≤ max (w439130.w559789.v885041 w v E') (w439130.w559789.v885041 w v (E - E')) := by
  have key : ∀ X, w439130.w559789.v885041 w v X = (w ((∏ i, v i) ^ 2 / v 0) * w X ^ 7) ^ 7 := by
    intro X
    unfold w439130.w559789.v885041
    rw [mul_div_right_comm, map_mul, map_pow]
  have hm : Monotone fun x : Γ => (w ((∏ i, v i) ^ 2 / v 0) * x ^ 7) ^ 7 := by
    intro a b hab
    dsimp only
    gcongr
  have hE : w E ≤ max (w E') (w (E - E')) := by
    have := w.map_add E' (E - E')
    rwa [add_sub_cancel] at this
  rw [key, key, key]
  exact (hm hE).trans hm.map_max.le


theorem w425584 : w176095 → w200138 → w608355 fun {_ _} _ _ _ {D} u {_} C =>
    ∀ y (d : (C.S y).Dir) (σ : Perm (Fin 4)),
      w135607 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) := by
  intro hG hQ K F _ _ _ _ _ D u w871936 w552858 B hB C y d σ τ E hE
  have h2 := w532641 (C.S y) d
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  have hπ : (u ∘ ⇑σ) ∘ ⇑τ = u ∘ ⇑(σ * τ) := rfl
  rw [hπ] at hE ⊢
  have hS := hG.1.2.1 K F D u w871936 _ _ _ h2 hap hfr
  rw [hS.2.1 σ]
  have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = (σ * τ) 0 ∧
      w439130.w559789.w293445 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ ⇑c.1) c.2 :=
    ⟨(σ * τ, E), rfl, hE⟩
  have w867565 := (hQ K F D u w871936 w552858 B hB C).2 y d ((σ * τ) 0)
  unfold w439130.w559789.w733006 at w867565
  rw [dif_pos hex] at w867565
  obtain ⟨hc0, hc⟩ := hex.choose_spec
  have hN := (hG.1.2.2.2.1 K F D (u ∘ ⇑(σ * τ)) (w591035 w871936 _) _ _ _ h2 hap
    hfr).2 E hE
  have hρ : ((σ * τ)⁻¹ * hex.choose.1) 0 = 0 := by
    rw [Perm.mul_apply, hc0]
    exact Equiv.symm_apply_apply (σ * τ) 0
  have hcomp :
      (u ∘ ⇑(σ * τ)) ∘ ⇑((σ * τ)⁻¹ * hex.choose.1) = u ∘ ⇑hex.choose.1 := by
    funext i
    simp [Perm.mul_apply]
  have h1 := hN.2 ((σ * τ)⁻¹ * hex.choose.1) hex.choose.2 hρ (by rw [hcomp]; exact hc)
  rw [hS.2.1 (σ * τ)] at h1
  have heq : w439130.w559789.v885041 ((C.S y).w d) (u ∘ ⇑(σ * τ)) hex.choose.2 =
      w439130.w559789.v885041 ((C.S y).w d) (u ∘ ⇑hex.choose.1) hex.choose.2 := by
    simp only [w439130.w559789.v885041, Function.comp_apply, Equiv.prod_comp, hc0]
  have hpos : 0 < w439130.w559789.w492462 D ((C.S y).w d) ((C.S y).δ d) u := zero_lt_iff.mpr hS.1
  calc _ ≤ max (w439130.w559789.v885041 ((C.S y).w d) (u ∘ ⇑(σ * τ)) hex.choose.2)
        (w439130.w559789.v885041 ((C.S y).w d) (u ∘ ⇑(σ * τ)) (E - hex.choose.2)) :=
        w683558 _ _ _ _
    _ ≤ (C.S y).w d 2 ^ 49 * w439130.w559789.w492462 D ((C.S y).w d) ((C.S y).δ d) u :=
        max_le (heq ▸ w867565) h1
    _ < _ := mul_lt_of_lt_one_left hpos (pow_lt_one₀ zero_le' h2 (by norm_num))

theorem w723587 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (w871936 : w439130.w559789.w897359 D u) (σ : Perm (Fin 4)) :
    w439130.w559789.w897359 D (u ∘ σ) := by
  obtain ⟨heq, w713276, hoff, i, j, hij⟩ := w871936
  refine ⟨?_, fun k => w713276 (σ k), fun k l h => hoff (σ k) (σ l) (σ.injective.ne h),
    σ.symm i, σ.symm j, by simpa using hij⟩
  show ∑ k, u (σ k) = 0
  rw [Equiv.sum_comp σ u]
  exact heq

theorem w213647 (f : Fin 4 → Γ) (σ : Perm (Fin 4)) :
    (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem w196021 (g : Fin 4 → Fin 4 → Γ) (σ : Perm (Fin 4)) :
    (Finset.univ.sup fun c : Fin 4 × Fin 4 => g (σ c.1) (σ c.2)) =
      Finset.univ.sup fun c : Fin 4 × Fin 4 => g c.1 c.2 := by
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup (f := fun c : Fin 4 × Fin 4 => g c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => g (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this

theorem w853869 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u :=
  w213647 (fun i => w (u i)) σ

theorem w497283 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    w439130.w559789.pp D w (u ∘ σ) i j = w439130.w559789.pp D w u (σ i) (σ j) := by
  unfold w439130.w559789.pp
  rw [w853869]
  rfl

theorem w958297 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    w439130.w559789.f670928 D w (u ∘ σ) = w439130.w559789.f670928 D w u := by
  unfold w439130.w559789.f670928
  simp only [w497283]
  exact w196021 (fun i j => w439130.w559789.pp D w u i j) σ

theorem w444663 : w176095 → w775528 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F),
    w 2 < 1 → v090508 2 w δ → w702175 w δ q → w135607 D w δ q u → w135607 D w δ q (w023256 u) →
    w439130.w559789.w623087 D w u → w (w793085 D δ (w023256 u)) = w (w793085 D δ u) := by
  intro hG K F _ _ _ _ _ D u w871936 w δ q h2 hA hF w270582 w712086 hN
  have w664087 := hG.1.2.2.2.2.2
  have w607907 := hG.1.2.1
  set c : Perm (Fin 4) := swap 0 2 * swap 1 3 with w839225
  have hac : w023256 u = u ∘ ⇑c := by
    funext i; fin_cases i <;> simp [w023256, w839225, swap_apply_of_ne_of_ne]
  have hc0 : c 0 = 2 := by simp [w839225, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc1 : c 1 = 3 := by simp [w839225, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have w009678 : c 2 = 0 := by simp [w839225, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc3 : c 3 = 1 := by simp [w839225, Perm.mul_apply, swap_apply_of_ne_of_ne]
  rw [hac] at w712086 ⊢
  have w963262 : w439130.w559789.w897359 D (u ∘ c) := w723587 w871936 c
  have w417024 : u 2 + u 3 = -(u 0 + u 1) := by
    have := w871936.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  have hnA : n746359 w (u ∘ c) = n746359 w u := w853869 w u c
  have hep : w439130.w559789.f670928 D w (u ∘ c) = w439130.w559789.f670928 D w u := w958297 D w u c
  have hnn : w439130.w559789.o153732 D w (u ∘ c) = w439130.w559789.o153732 D w u := by
    unfold w439130.w559789.o153732
    rw [w497283, w497283, hc0, hc1, w009678, hc3]
    exact max_comm _ _
  have w890153 : v081207 w (u ∘ c) = v081207 w u := by
    unfold v081207
    rw [hnA]
    simp only [Function.comp_apply, hc0, hc1, w009678, hc3]
    rw [min_comm]
  have w631487 : w439130.w559789.w623087 D w (u ∘ c) := by
    obtain ⟨h1, h2', h3⟩ := hN
    refine ⟨by rw [hnn, hep]; exact h1, ?_, ?_⟩
    · simp only [Function.comp_apply, hc0, hc1]
      rw [w417024, Valuation.map_neg]; exact h3
    · simp only [Function.comp_apply, hc0, hc1, hc3]
      rw [w417024, Valuation.map_neg]; exact h2'
  obtain ⟨hR, -⟩ := (w664087 K F D u w871936 w δ q h2 hA hF w270582 hN.1).2.2 hN
  obtain ⟨hRA, -⟩ := (w664087 K F D (u ∘ c) w963262 w δ q h2 hA hF w712086
    (by rw [hnn, hep]; exact hN.1)).2.2 w631487
  obtain ⟨w221876, w296263, -⟩ := w607907 K F D u w871936 w δ q h2 hA hF
  have hjs : w439130.w559789.w541482 D w δ u = w439130.w559789.w541482 D w δ (u ∘ c) := by
    have e : (v081207 w u * w439130.w559789.f670928 D w u) ^ 6 * w439130.w559789.w541482 D w δ u ^ 8 =
        (v081207 w u * w439130.w559789.f670928 D w u) ^ 6 * w439130.w559789.w541482 D w δ (u ∘ c) ^ 8 := by
      rw [← hR, ← w296263 c, hRA, w890153, hep]
    have h0 : (v081207 w u * w439130.w559789.f670928 D w u) ^ 6 ≠ 0 := by
      intro h0; apply w221876; rw [hR, h0, zero_mul]
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp (mul_left_cancel₀ h0 e)
  unfold w439130.w559789.w541482 at hjs
  rw [if_pos hN, if_pos w631487, hnA] at hjs
  have hP : (∏ i, (u ∘ c) i) = ∏ i, u i := Equiv.prod_comp c u
  rw [hP, map_mul, map_mul, map_pow, map_pow] at hjs
  have w442826 : n746359 w u ^ 3 ≠ 0 := by
    refine pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le ?_
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))))
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (w871936.ne 0))
  have hpr : w (∏ i, u i) ≠ 0 :=
    (Valuation.ne_zero_iff w).mpr (Finset.prod_ne_zero_iff.mpr fun i _ => w871936.ne i)
  have w586233 := mul_left_cancel₀ hpr (mul_right_cancel₀ w442826 hjs)
  exact ((pow_left_inj₀ zero_le zero_le (by norm_num)).mp w586233).symm

theorem w395137 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (a b : Fin 4 × Fin 4)
    (ha : u a.1 * u a.2 * v407895 D (u a.1 / u a.2) ^ 7 ≠ 0)
    (hb : u b.1 * u b.2 * v407895 D (u b.1 / u b.2) ^ 7 ≠ 0) :
    u b.1 * u b.2 * v407895 D (u b.1 / u b.2) ^ 7 / (u a.1 * u a.2 * v407895 D (u a.1 / u a.2) ^ 7) ∈
      w606219 D δ q u := by
  have w678417 := fun i => w692094 (q := q) (w505528 D δ u i 0 0).2.1
  have w194861 := fun i j => w692094 (q := q) (w505528 D δ u i j 0).2.2.2.1
  have w417379 := fun i j => w176019 (w176019 (w678417 i) (w678417 j))
    (w628067 (w194861 i j) 7)
  exact w434295 (w823056 (w417379 b.1 b.2) (w417379 a.1 a.2)) (by norm_num)
    (div_ne_zero hb ha)

theorem w093812 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F}
    (hT : w247807 w w' (w606219 D δ q u) len) (hu : ∀ i, u i ≠ 0)
    (a b : Fin 4 × Fin 4) (h : w439130.w559789.pp D w u a.1 a.2 < w439130.w559789.pp D w u b.1 b.2) :
    w439130.w559789.pp D w' u a.1 a.2 < w439130.w559789.pp D w' u b.1 b.2 := by
  have key : ∀ v : Valuation F Γ, w439130.w559789.pp D v u a.1 a.2 < w439130.w559789.pp D v u b.1 b.2 ↔
      v (u a.1 * u a.2 * v407895 D (u a.1 / u a.2) ^ 7) <
        v (u b.1 * u b.2 * v407895 D (u b.1 / u b.2) ^ 7) := by
    intro v
    unfold w439130.w559789.pp
    have h0 : 0 < n746359 v u :=
      lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hu 0))
        (Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ 0))
    exact div_lt_div_iff_of_pos_right (pow_pos h0 2)
  rw [key] at h ⊢
  have hb : u b.1 * u b.2 * v407895 D (u b.1 / u b.2) ^ 7 ≠ 0 := by
    intro e
    rw [e, map_zero] at h
    exact not_lt_zero h
  by_cases ha : u a.1 * u a.2 * v407895 D (u a.1 / u a.2) ^ 7 = 0
  · rw [ha, map_zero]
    exact zero_lt_iff.mpr (by simpa using hb)
  · rw [← not_le] at h ⊢
    rwa [← w643483 hT ha (w395137 D δ q u a b ha hb)]

theorem w624423 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F}
    (hT : w247807 w w' (w606219 D δ q u) len) (w871936 : w439130.w559789.w897359 D u)
    (h : w439130.w559789.w623087 D w u) : w439130.w559789.w623087 D w' u := by
  obtain ⟨h1, h2, h3⟩ := h
  have hu := w871936.ne
  have w272534 : u 0 + u 1 ≠ 0 := w871936.off 0 1 (by decide)
  have w381933 := w692094 (q := q) (w505528 D δ u 0 1 0).2.2.1
  have tr : ∀ i, w (u 0 + u 1) < w (u i) → w' (u 0 + u 1) < w' (u i) := by
    intro i hi
    rw [← not_le] at hi ⊢
    rwa [← w643483 hT w272534 (w434295 (w823056
      (w692094 (q := q) (w505528 D δ u i 0 0).2.1) w381933) (by norm_num)
      (div_ne_zero (hu i) w272534))]
  refine ⟨?_, tr 1 h2, tr 3 h3⟩
  unfold w439130.w559789.o153732 w439130.w559789.f670928 at h1 ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.mp h1
  rw [max_lt_iff] at hc
  exact lt_of_lt_of_le (max_lt (w093812 hT hu (0, 1) c hc.1)
    (w093812 hT hu (2, 3) c hc.2))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D w' u c.1 c.2)
      (Finset.mem_univ c))

theorem w526754 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) : S.w d 2 = S.w579066 2 ∧ S.w579066 2 < 1 := by
  refine ⟨?_, ?_⟩
  · by_cases h0 : (2 : F) = 0
    · simp [h0]
    have hc : w875373 (S.w d 2) = 0 := by
      have := S.const d 2
      rwa [map_ofNat] at this
    exact w827019 (by simpa using h0) (by simpa using h0) (S.size d 2)
      (by rw [hc, S.w342915])
  · have := S.small
    simpa [Nat.cast_ofNat] using this

theorem w640826 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x : F} (hx : x ≠ 0) : v407895 D x⁻¹ = -v407895 D x := by
  unfold v407895
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem w996988 (a b J L Θ : Γ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (b * J / L) ^ 2 = Θ * (b / a) ↔ (a * J / L) ^ 2 / (a / b) = Θ := by
  rw [div_eq_iff (div_ne_zero ha hb)]
  constructor <;> intro h <;> field_simp at h ⊢ <;> exact h

theorem w625092 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (Θ : Γ)
    (hj : w (w793085 D δ (w023256 u)) = w (w793085 D δ u)) :
    w (u 3 * w793085 D δ (w023256 u) / lam D (w023256 u)) ^ 2 = Θ * w (u 3 / u 1) ↔
      w ((u 1 * w793085 D δ u / lam D u) ^ 2 / (u 1 / u 3)) = Θ := by
  have h13 : u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  have hl : lam D (w023256 u) = -lam D u := by
    show v407895 D (u 3 / u 1) = -v407895 D (u 1 / u 3)
    rw [← inv_div]
    exact w640826 D h13
  rw [hl, div_neg, Valuation.map_neg]
  simp only [map_div₀, map_mul, map_pow, hj]
  exact w996988 _ _ _ _ _ ((Valuation.ne_zero_iff w).mpr (hu 1))
    ((Valuation.ne_zero_iff w).mpr (hu 3))

end w857672

theorem w784624 : w176095 → w200138 → w608355 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, v081207 ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → w875373 L = 0 → Θ ≠ 0 → w875373 Θ = 0 →
    ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → Θ ≤ (C.S y).w579066 2 → Θ ≤ (C.S y').w579066 2 →
      One D ((C.S y).w d) ((C.S y).δ d) u L Θ → w859662 ((C.S y).w d) u = u →
      (C.S y).w d (u 1) = n746359 ((C.S y).w d) u → (C.S y).w d (u 2 + u 3) < (C.S y).w d (u 3) →
      w960669 D ((C.S y').w d') ((C.S y').δ d') (w023256 u) Θ := by
  intro hG hQ K F _ _ _ _ _ D u w871936 w552858 B hB C hx L Θ hL w270582 hΘ w248932 y d y' d' hE h2 h2' h1 e hP hc
  obtain ⟨hδ, hq, len, -, w706548⟩ := C.edge _ _ hE
  have hT : w247807 ((C.S y).w d) ((C.S y').w d')
      (w606219 D ((C.S y).δ d) (C.q y d) u) len := w706548
  have w472162 : (C.S y).δ d = (C.S y').δ d' := hδ
  have hq' : C.q y d = C.q y' d' := hq
  have w739633 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  obtain ⟨w370319, w801723⟩ := w857672.w526754 (C.S y) d
  obtain ⟨w670403, w886774⟩ := w857672.w526754 (C.S y') d'
  have w503105 : (C.S y).w d 2 < 1 := w370319 ▸ w801723
  have w238543 : (C.S y').w d' 2 < 1 := w670403 ▸ w886774
  have w570614 : Θ ≤ (C.S y).w d 2 := w370319 ▸ h2
  have w860464 := h1
  unfold w439130.w559789.One at w860464
  rw [e] at w860464
  obtain ⟨w831488, -, -, w627908⟩ := w860464
  have hl : (C.S y).w d (lam D u) ≠ 0 := fun h0 => hL (by rw [← w831488, h0])
  have hnn := w857672.w077220 w871936 ((C.S y).w d) ((C.S y).δ d) Θ w503105 w570614 hl hP hc w627908
  have w704676 : u 0 + u 1 = -(u 2 + u 3) := by
    have := w871936.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  have h31 : (C.S y).w d (u 3) ≤ (C.S y).w d (u 1) := (w535365 _ u 1).mp hP 3
  have hN : w439130.w559789.w623087 D ((C.S y).w d) u :=
    ⟨hnn, by rw [w704676, Valuation.map_neg]; exact lt_of_lt_of_le hc h31,
      by rw [w704676, Valuation.map_neg]; exact hc⟩
  have hN' : w439130.w559789.w623087 D ((C.S y').w d') u := w857672.w624423 hT w871936 hN
  set c : Perm (Fin 4) := swap 0 2 * swap 1 3 with w839225
  have hac : w023256 u = u ∘ ⇑c := by
    funext i; fin_cases i <;> simp [w023256, w839225, swap_apply_of_ne_of_ne]
  have hc0 : c 0 = 2 := by simp [w839225, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc1 : c 1 = 3 := by simp [w839225, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc3 : c 3 = 1 := by simp [w839225, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have w781453 := w857672.w425584 hG hQ K F D u w871936 w552858 B hB C y d 1
  have w274104 := w857672.w425584 hG hQ K F D u w871936 w552858 B hB C y d c
  have w360244 := w857672.w425584 hG hQ K F D u w871936 w552858 B hB C y' d' 1
  have w823121 := w857672.w425584 hG hQ K F D u w871936 w552858 B hB C y' d' c
  rw [← hac] at w274104 w823121
  simp only [Perm.coe_one, Function.comp_id] at w781453 w360244
  have w513829 := w857672.w444663 hG K F D u w871936 ((C.S y).w d) ((C.S y).δ d) (C.q y d)
    w503105 ((C.S y).ap d) (C.frob y d) w781453 w274104 hN
  have hJ' := w857672.w444663 hG K F D u w871936 ((C.S y').w d') ((C.S y').δ d')
    (C.q y' d') w238543 ((C.S y').ap d') (C.frob y' d') w360244 w823121 hN'
  rw [← w472162] at hJ'
  have w857388 : v090508 2 ((C.S y').w d') ((C.S y).δ d) := by rw [w472162]; exact (C.S y').ap d'
  rw [← w472162, hac]
  refine w358262 c hT w871936 w739633 ((C.S y).ap d) w857388 w248932 (fun hPc hh => ?_)
    (by rw [← hac]; exact w627908)
  obtain ⟨-, -, -, -, w383179⟩ := hh hPc
  simp only [Function.comp_apply, hc0, hc1, hc3, ← hac] at w383179 ⊢
  rw [if_pos hc] at w383179
  have hb : ∀ i, u i ≠ 0 := w871936.ne
  have w678417 : ∀ i, u i = 0 ∨ u i ∈ w111896 1 (w565273 D ((C.S y).δ d) (C.q y d) u) := fun i =>
    w692094 (w505528 D _ u i 0 0).2.1
  have w384322 : w793085 D ((C.S y).δ d) u = 0 ∨
      w793085 D ((C.S y).δ d) u ∈ w111896 1 (w565273 D ((C.S y).δ d) (C.q y d) u) :=
    w692094 (w505528 D _ u 0 0 0).2.2.2.2.2
  have w447730 : lam D u = 0 ∨ lam D u ∈ w111896 1 (w565273 D ((C.S y).δ d) (C.q y d) u) :=
    w692094 (w505528 D _ u 1 3 0).2.2.2.1
  have w167091 := (w857672.w625092 D _ _ hb Θ w513829).mp w383179
  refine ⟨(u 1 * w793085 D ((C.S y).δ d) u / lam D u) ^ 2 / (u 1 / u 3), w823056
    (w628067 (w823056 (w176019 (w678417 1) w384322) w447730) 2)
    (w823056 (w678417 1) (w678417 3)), fun h0 => hΘ (by rw [← w167091, h0, map_zero]), w167091,
    fun hX' => ?_⟩
  have hc' : (C.S y').w d' (u 2 + u 3) < (C.S y').w d' (u 3) := by
    have := hN'.2.2; rwa [w704676, Valuation.map_neg] at this
  rw [if_pos hc']
  exact (w857672.w625092 D _ _ hb Θ hJ').mpr hX'

theorem w857672 : w176095 → w200138 → w608355 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, v081207 ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → w875373 L = 0 → Θ ≠ 0 → w875373 Θ = 0 →
    ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → Θ ≤ (C.S y).w579066 2 → Θ ≤ (C.S y').w579066 2 →
      One D ((C.S y).w d) ((C.S y).δ d) u L Θ → One D ((C.S y').w d') ((C.S y').δ d') u L Θ := by
  intro hG hQ K F _ _ _ _ _ D u w871936 w552858 B hB C hx L Θ hL w270582 hΘ w248932 y d y' d' hE h2 h2' h1
  obtain ⟨hδ, -, len, -, w706548⟩ := C.edge _ _ hE
  have hT : w247807 ((C.S y).w d) ((C.S y').w d')
      (w606219 D ((C.S y).δ d) (C.q y d) u) len := w706548
  have w472162 : (C.S y).δ d = (C.S y').δ d' := hδ
  have w739633 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have w857388 : v090508 2 ((C.S y').w d') ((C.S y).δ d) := by rw [w472162]; exact (C.S y').ap d'
  rw [← w472162]
  refine w501152 hT w871936 w739633 ((C.S y).ap d) w857388 hL w270582 hΘ w248932 (fun e hP hc => ?_) h1
  rw [w472162]
  exact w784624 hG hQ K F D u w871936 w552858 B hB C hx L Θ hL w270582 hΘ w248932 y d y' d' hE
    h2 h2' h1 e hP hc

theorem w135896 {F : Type} [Field F] (N : ℕ) (hN : 1 ≤ N) (a : F) (l : List F) :
    a ∈ w111896 N (a :: l) := by
  refine ⟨fun i => if i.val = 0 then 1 else 0, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs <;> simp <;> exact_mod_cast hN
  · rw [Finset.prod_eq_single (⟨0, by simp⟩ : Fin (a :: l).length)]
    · simp
    · intro b _ hb
      have : b.val ≠ 0 := fun h => hb (Fin.ext h)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem w063510 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) : (2 : F) ∈ w606219 D δ q u := by
  unfold w606219 w439130.w559789.w083519
  rw [List.cons_append]
  exact w135896 400 (by norm_num) 2 _

theorem w461213 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (hl : w553964 a = w553964 b)
    (ho : w875373 a = w875373 b) : a = b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have h1 : (ofLex (Multiplicative.toAdd a')).1 = (ofLex (Multiplicative.toAdd b')).1 := by
    simpa [w553964] using hl
  have h2 : (ofLex (Multiplicative.toAdd a')).2 = (ofLex (Multiplicative.toAdd b')).2 := by
    simpa [w875373] using ho
  have h3 : a' = b' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    exact Prod.ext h1 h2
  rw [h3]

theorem w081507 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) {B : Set F} (C : w280684 D B fun δ q => w606219 D δ q u) (x y : C.V) :
    (C.S x).w579066 2 = (C.S y).w579066 2 := by
  have h2K : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have h2 : (2 : F) ≠ 0 := by
    rw [h2K]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have w088828 : ∀ (z : C.V) d, w875373 ((C.S z).w d 2) = 0 := fun z d => by
    rw [h2K]
    exact (C.S z).const d 2
  have hlg : ∀ z, w553964 ((C.S z).w579066 2) = w553964 ((C.S C.root).w579066 2) := by
    intro z
    induction C.conn z with
    | refl => rfl
    | tail _ hst ih =>
      obtain ⟨e, e', he⟩ := hst
      obtain ⟨_, _, len, _, hT⟩ := C.edge _ _ he
      have hE := (hT 2 (w063510 D _ _ u)).2.1
      simp only [w088828, Int.cast_zero, mul_zero, sub_zero] at hE
      rw [← ih, ← (C.S _).size e' 2, hE, (C.S _).size e 2]
  apply w461213 _ _ ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
  · rw [hlg x, hlg y]
  · rw [(C.S x).w342915 2, (C.S y).w342915 2]


theorem w347833 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v407895 D (x / y) = v407895 D x - v407895 D y := by
  unfold v407895
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem w226414 {c α β x y t z : Γ} (hc : c < 1) (hα : α ≤ c) (hβ : β ≤ c)
    (ht : t ≤ max x y) (hz : z ≤ max (α * x) (β * y)) :
    max (α * β * t ^ 7) (z ^ 7) ≤ c * max (α * x ^ 7) (β * y ^ 7) := by
  have w833170 : c ^ 6 ≤ c := by
    rw [pow_succ]
    exact mul_le_of_le_one_left' (pow_le_one' hc.le 5)
  apply max_le
  · rcases le_total y x with h | h
    · rw [max_eq_left h] at ht
      calc α * β * t ^ 7 ≤ α * c * x ^ 7 :=
            mul_le_mul' (mul_le_mul_right hβ α) (pow_le_pow_left' ht 7)
        _ = c * (α * x ^ 7) := by rw [mul_comm α c, mul_assoc]
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_left _ _) c
    · rw [max_eq_right h] at ht
      calc α * β * t ^ 7 ≤ c * β * y ^ 7 :=
            mul_le_mul' (mul_le_mul_left hα β) (pow_le_pow_left' ht 7)
        _ = c * (β * y ^ 7) := by rw [mul_assoc]
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_right _ _) c
  · rcases le_total (β * y) (α * x) with h | h
    · rw [max_eq_left h] at hz
      calc z ^ 7 ≤ (α * x) ^ 7 := pow_le_pow_left' hz 7
        _ = α ^ 6 * (α * x ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ c ^ 6 * (α * x ^ 7) := mul_le_mul_left (pow_le_pow_left' hα 6) _
        _ ≤ c * (α * x ^ 7) := mul_le_mul_left w833170 _
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_left _ _) c
    · rw [max_eq_right h] at hz
      calc z ^ 7 ≤ (β * y) ^ 7 := pow_le_pow_left' hz 7
        _ = β ^ 6 * (β * y ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ c ^ 6 * (β * y ^ 7) := mul_le_mul_left (pow_le_pow_left' hβ 6) _
        _ ≤ c * (β * y ^ 7) := mul_le_mul_left w833170 _
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_right _ _) c

theorem w767637 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) (w : Valuation F Γ) (h2 : w 2 < 1)
    (hs : max (w (u 0)) (w (u 1)) ≤ w 2 * n746359 w u) : w439130.w559789.o153732 D w u < w439130.w559789.f670928 D w u := by
  have ha0 := hu.ne 0
  have w350689 := hu.ne 1
  have w158765 := hu.ne 2
  have w773225 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hpos : 0 < n746359 w u := lt_of_lt_of_le ((Valuation.pos_iff w).2 ha0) (hle 0)
  have h0 : w (u 0) ≤ w 2 * n746359 w u := le_trans (le_max_left _ _) hs
  have h1 : w (u 1) ≤ w 2 * n746359 w u := le_trans (le_max_right _ _) hs
  have w621878 : w 2 * n746359 w u < n746359 w u := mul_lt_of_lt_one_left hpos h2
  have w254759 : w (u 0 + u 1) < n746359 w u := lt_of_le_of_lt (le_trans (w.map_add _ _) hs) w621878
  have h23 : w (u 2 + u 3) < n746359 w u := by
    have : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    rw [this, Valuation.map_neg]
    exact w254759
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => w (u i))
  have hi' : n746359 w u = w (u i) := hi
  have w282191 : w (u 2) = n746359 w u ∧ w (u 3) = n746359 w u := by
    fin_cases i
    · exact absurd (lt_of_le_of_lt (hi'.trans_le h0) w621878) (lt_irrefl _)
    · exact absurd (lt_of_le_of_lt (hi'.trans_le h1) w621878) (lt_irrefl _)
    · have a : w (u 2) = n746359 w u := hi'.symm
      refine ⟨a, le_antisymm (hle 3) ?_⟩
      by_contra hlt
      push Not at hlt
      have := w.map_add_eq_of_lt_left (x := u 2) (y := u 3) (by rw [a]; exact hlt)
      rw [this, a] at h23
      exact lt_irrefl _ h23
    · have a : w (u 3) = n746359 w u := hi'.symm
      refine ⟨le_antisymm (hle 2) ?_, a⟩
      by_contra hlt
      push Not at hlt
      have := w.map_add_eq_of_lt_right (x := u 2) (y := u 3) (by rw [a]; exact hlt)
      rw [this, a] at h23
      exact lt_irrefl _ h23
  obtain ⟨w503105, w466624⟩ := w282191
  have hα : w (u 0 / u 3) ≤ w 2 := by
    rw [map_div₀, w466624, div_le_iff₀ hpos]
    exact h0
  have hβ : w (u 1 / u 3) ≤ w 2 := by
    rw [map_div₀, w466624, div_le_iff₀ hpos]
    exact h1
  have w803544 : w (u 2 / u 3) = 1 := by rw [map_div₀, w503105, w466624, div_self hpos.ne']
  have w223115 : w (u 3 / u 2) = 1 := by rw [map_div₀, w503105, w466624, div_self hpos.ne']
  have w101500 : v407895 D (u 0 / u 1) = v407895 D (u 0 / u 3) - v407895 D (u 1 / u 3) := by
    rw [w347833 D ha0 w350689, w347833 D ha0 w773225,
      w347833 D w350689 w773225]
    ring
  have w117594 : v407895 D (u 2 / u 3) =
      -((u 0 / u 3) * v407895 D (u 0 / u 3) + (u 1 / u 3) * v407895 D (u 1 / u 3)) * (u 3 / u 2) := by
    rw [w347833 D w158765 w773225, w347833 D ha0 w773225,
      w347833 D w350689 w773225]
    unfold v407895
    have key : (D (u 2) / u 2 - D (u 3) / u 3) - (-((u 0 / u 3) * (D (u 0) / u 0 - D (u 3) / u 3) +
        (u 1 / u 3) * (D (u 1) / u 1 - D (u 3) / u 3)) * (u 3 / u 2)) =
        (D (u 0) + D (u 1) + D (u 2) + D (u 3)) / u 2 -
          D (u 3) * (u 0 + u 1 + u 2 + u 3) / (u 2 * u 3) := by
      field_simp
      ring
    rw [hD, hsum, zero_div, mul_zero, zero_div, sub_zero, sub_eq_zero] at key
    exact key
  have ht : w (v407895 D (u 0 / u 1)) ≤ max (w (v407895 D (u 0 / u 3))) (w (v407895 D (u 1 / u 3))) := by
    rw [w101500]
    exact w.map_sub _ _
  have hz : w (v407895 D (u 2 / u 3)) ≤ max (w (u 0 / u 3) * w (v407895 D (u 0 / u 3)))
      (w (u 1 / u 3) * w (v407895 D (u 1 / u 3))) := by
    rw [w117594, map_mul, w223115, mul_one, Valuation.map_neg]
    have := w.map_add (u 0 / u 3 * v407895 D (u 0 / u 3)) (u 1 / u 3 * v407895 D (u 1 / u 3))
    rwa [map_mul, map_mul] at this
  have hb := w226414 h2 hα hβ ht hz
  have w704676 : pp D w u 0 1 = w (u 0 / u 3 * (u 1 / u 3) * v407895 D (u 0 / u 1) ^ 7) := by
    unfold pp
    rw [← w466624, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    ring
  have w417024 : pp D w u 2 3 = w (u 2 / u 3 * v407895 D (u 2 / u 3) ^ 7) := by
    unfold pp
    rw [← w466624, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    field_simp
  have w973938 : pp D w u 0 3 = w (u 0 / u 3 * v407895 D (u 0 / u 3) ^ 7) := by
    unfold pp
    rw [← w466624, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    field_simp
  have w499652 : pp D w u 1 3 = w (u 1 / u 3 * v407895 D (u 1 / u 3) ^ 7) := by
    unfold pp
    rw [← w466624, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    field_simp
  rw [map_mul, map_mul, map_pow] at w704676
  rw [map_mul, map_pow, w803544, one_mul] at w417024
  rw [map_mul, map_pow] at w973938 w499652
  have hM : 0 < max (w (u 0 / u 3) * w (v407895 D (u 0 / u 3)) ^ 7)
      (w (u 1 / u 3) * w (v407895 D (u 1 / u 3)) ^ 7) := by
    rcases hu.w727026 with ⟨j, k, hjk⟩
    by_contra w635673
    push Not at w635673
    have hg0 : v407895 D (u 0 / u 3) = 0 := by
      have h := le_antisymm ((le_max_left _ _).trans w635673) zero_le
      rw [mul_eq_zero, (Valuation.zero_iff w).trans (div_eq_zero_iff.trans (or_iff_left w773225)),
        pow_eq_zero_iff (by norm_num), Valuation.zero_iff] at h
      exact h.resolve_left ha0
    have hg1 : v407895 D (u 1 / u 3) = 0 := by
      have h := le_antisymm ((le_max_right _ _).trans w635673) zero_le
      rw [mul_eq_zero, (Valuation.zero_iff w).trans (div_eq_zero_iff.trans (or_iff_left w773225)),
        pow_eq_zero_iff (by norm_num), Valuation.zero_iff] at h
      exact h.resolve_left w350689
    have hg2 : v407895 D (u 2 / u 3) = 0 := by rw [w117594, hg0, hg1]; ring
    have he : ∀ m, v407895 D (u m) = v407895 D (u 3) := by
      intro m
      fin_cases m
      · rw [w347833 D ha0 w773225, sub_eq_zero] at hg0; exact hg0
      · rw [w347833 D w350689 w773225, sub_eq_zero] at hg1; exact hg1
      · rw [w347833 D w158765 w773225, sub_eq_zero] at hg2; exact hg2
      · rfl
    have hq : u j / u k ≠ 0 := div_ne_zero (hu.ne j) (hu.ne k)
    have : D (u j / u k) = v407895 D (u j / u k) * (u j / u k) := (div_mul_cancel₀ _ hq).symm
    rw [w347833 D (hu.ne j) (hu.ne k), he j, he k, sub_self, zero_mul] at this
    exact hjk this
  show max (pp D w u 0 1) (pp D w u 2 3) <
    Finset.univ.sup fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
  have hep : max (pp D w u 0 3) (pp D w u 1 3) ≤
      Finset.univ.sup fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2 :=
    max_le
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (0, 3)))
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3)))
  rw [w973938, w499652] at hep
  rw [w704676, w417024]
  exact lt_of_le_of_lt hb (lt_of_lt_of_le (mul_lt_of_lt_one_left hM h2) hep)

def w276563 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (L Θ : Γ) : Prop :=
  w 2 < 1 ∧ v090508 2 w δ ∧ w702175 w δ q ∧ w135607 D w δ q u ∧
  (∀ (σ : Perm (Fin 4)) E, w293445 D w δ q (u ∘ σ) E → v885041 w (u ∘ σ) E ≤ w 2 ^ 49 * w439130.w559789.w492462 D w δ u) ∧
  w439130.w559789.o153732 D w u < w439130.w559789.f670928 D w u ∧ w (lam D (w859662 w u)) = L ∧ L ≠ 0 ∧ w875373 L = 0 ∧
  w439130.w559789.w492462 D w δ u = Θ ^ 28 * L ^ 98 ∧ Θ ≠ 0 ∧ w875373 Θ = 0 ∧ Θ < 1

theorem w996536 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) (w : Valuation F Γ) (d : Fin 4)
    (h : ∀ b, b ≠ d → w (u b) < n746359 w u) : False := by
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hN : n746359 w u = w (u m) := hm
  have w595136 : n746359 w u ≠ 0 := by rw [hN]; exact (Valuation.ne_zero_iff w).2 (hu.ne m)
  have hd : w (u d) < n746359 w u := by
    have hs := Finset.add_sum_erase Finset.univ u (Finset.mem_univ d)
    rw [hu.eq] at hs
    have he : u d = -∑ b ∈ Finset.univ.erase d, u b := eq_neg_of_add_eq_zero_left hs
    rw [he, Valuation.map_neg]
    exact Valuation.map_sum_lt w w595136 fun b hb => h b (Finset.ne_of_mem_erase hb)
  by_cases w424745 : m = d
  · subst w424745
    rw [hN] at hd
    exact lt_irrefl _ hd
  · have hm' := h m w424745
    rw [hN] at hm'
    exact lt_irrefl _ hm'

theorem w436095 {F : Type} [Field F] (w : Valuation F Γ) {v : Fin 4 → F}
    (w573381 : v 0 ≠ 0) (h : v081207 w v < 1) :
    (w (v 0) < n746359 w v ∧ w (v 1) < n746359 w v) ∨ (w (v 2) < n746359 w v ∧ w (v 3) < n746359 w v) := by
  have hN : 0 < n746359 w v := lt_of_lt_of_le ((Valuation.pos_iff w).2 w573381)
    (w217165.w726496 w v 0)
  unfold v081207 at h
  rw [div_lt_one₀ hN, min_lt_iff, max_lt_iff, max_lt_iff] at h
  exact h

theorem w875063 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {v : Fin 4 → F} (w573381 : w439130.w559789.w897359 D v) (w : Valuation F Γ)
    (hT : ¬ w623087 D w v → v081207 w v < 1) :
    v081207 w v < 1 ∨ ∀ a, w (v a) = n746359 w v := by
  by_cases hn : w623087 D w v
  · obtain ⟨-, h1, h3⟩ := hn
    have w704676 : w (v 0) = w (v 1) := by
      by_contra w713276
      rw [Valuation.map_add_of_distinct_val w w713276] at h1
      exact absurd h1 (not_lt.2 (le_max_right _ _))
    have hs : v 2 + v 3 = -(v 0 + v 1) := by
      have := w573381.eq
      rw [Fin.sum_univ_four] at this
      linear_combination this
    have w977972 : w (v 2 + v 3) < w (v 3) := by rw [hs, Valuation.map_neg]; exact h3
    have w417024 : w (v 2) = w (v 3) := by
      by_contra w713276
      rw [Valuation.map_add_of_distinct_val w w713276] at w977972
      exact absurd w977972 (not_lt.2 (le_max_right _ _))
    have hN : 0 < n746359 w v := lt_of_lt_of_le ((Valuation.pos_iff w).2 (w573381.ne 0))
      (w217165.w726496 w v 0)
    by_cases hb : w (v 1) = n746359 w v ∧ w (v 3) = n746359 w v
    · right
      intro a
      fin_cases a
      · exact w704676.trans hb.1
      · exact hb.1
      · exact w417024.trans hb.2
      · exact hb.2
    · left
      unfold v081207
      rw [div_lt_one₀ hN, w704676, w417024, max_self, max_self, min_lt_iff]
      rcases not_and_or.1 hb with h | h
      · exact Or.inl (lt_of_le_of_ne (w217165.w726496 w v 1) h)
      · exact Or.inr (lt_of_le_of_ne (w217165.w726496 w v 3) h)
  · exact Or.inl (hT hn)

theorem w903399 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (hN : ∀ a, w (u a) = n746359 w u) (a b c : Fin 4) :
    pp D w u a c ≤ max (pp D w u a b) (pp D w u b c) := by
  unfold pp
  rw [w217165.w477799 D (hu a) (hu b) (hu c)]
  simp only [Valuation.map_mul, Valuation.map_pow, hN]
  rcases le_total (w (v407895 D (u a / u b))) (w (v407895 D (u b / u c))) with h | h
  · refine le_trans ?_ (le_max_right _ _)
    have : w (v407895 D (u a / u b) + v407895 D (u b / u c)) ≤ w (v407895 D (u b / u c)) :=
      (Valuation.map_add _ _ _).trans (max_le h le_rfl)
    gcongr
    exact zero_le
  · refine le_trans ?_ (le_max_left _ _)
    have : w (v407895 D (u a / u b) + v407895 D (u b / u c)) ≤ w (v407895 D (u a / u b)) :=
      (Valuation.map_add _ _ _).trans (max_le le_rfl h)
    gcongr
    exact zero_le

theorem w627398 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (hN : ∀ a, w (u a) = n746359 w u)
    (h1 : pp D w u 0 1 < w439130.w559789.f670928 D w u) (h2 : pp D w u 0 2 < w439130.w559789.f670928 D w u)
    (h3 : pp D w u 0 3 < w439130.w559789.f670928 D w u) : False := by
  have h0 : ∀ a, pp D w u 0 a < w439130.w559789.f670928 D w u := by
    have w783849 : pp D w u 0 0 < w439130.w559789.f670928 D w u := by
      rw [w217165.w243970 D w hu]; exact lt_of_le_of_lt zero_le h1
    intro a
    fin_cases a
    exacts [w783849, h1, h2, h3]
  have hlt : ∀ a b, pp D w u a b < w439130.w559789.f670928 D w u := fun a b =>
    lt_of_le_of_lt (w903399 D w hu hN a 0 b)
      (max_lt (by rw [w217165.w560660 D w hu]; exact h0 a) (h0 b))
  have hpos : ⊥ < w439130.w559789.f670928 D w u := lt_of_le_of_lt bot_le h1
  have hs : w439130.w559789.f670928 D w u < w439130.w559789.f670928 D w u :=
    (Finset.sup_lt_iff (s := Finset.univ) hpos).2 fun (c : Fin 4 × Fin 4) _ => hlt c.1 c.2
  exact lt_irrefl _ hs

theorem w280631 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (hN : ∀ a, w (u a) = n746359 w u) {i j : Fin 3} (hij : i ≠ j)
    (hi : w439130.w559789.o153732 D w (w694462 i u) < w439130.w559789.f670928 D w u)
    (hj : w439130.w559789.o153732 D w (w694462 j u) < w439130.w559789.f670928 D w u) : False := by
  have hT : ∀ a b c, pp D w u a b < w439130.w559789.f670928 D w u → pp D w u b c < w439130.w559789.f670928 D w u →
      pp D w u a c < w439130.w559789.f670928 D w u := fun a b c h h' =>
    lt_of_le_of_lt (w903399 D w hu hN a b c) (max_lt h h')
  have hS : ∀ a b, pp D w u a b < w439130.w559789.f670928 D w u → pp D w u b a < w439130.w559789.f670928 D w u :=
    fun a b h => by rw [w217165.w560660 D w hu]; exact h
  fin_cases i <;> fin_cases j <;>
    simp [w439130.w559789.o153732, w694462, w217165.w428926, swap_apply_def] at hi hj hij
  · exact w627398 D w hu hN hi.1 hj.1 (hT 0 2 3 hj.1 hi.2)
  · exact w627398 D w hu hN hi.1 (hT 0 3 2 hj.1 (hS 2 3 hi.2)) hj.1
  · exact w627398 D w hu hN hj.1 hi.1 (hT 0 2 3 hi.1 hj.2)
  · exact w627398 D w hu hN (hT 0 2 1 hi.1 hj.2) hi.1 hj.1
  · exact w627398 D w hu hN hj.1 (hT 0 3 2 hi.1 (hS 2 3 hj.2)) hi.1
  · exact w627398 D w hu hN (hT 0 2 1 hj.1 hi.2) hj.1 hi.1

theorem w575455 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) (w : Valuation F Γ) {i j : Fin 3}
    (hij : i ≠ j) (hi : v081207 w (w694462 i u) < 1) (hj : v081207 w (w694462 j u) < 1) : False := by
  have hi' := w436095 w ((w217165.w568921 hu (swap 1 i.succ)).ne 0) hi
  have hj' := w436095 w ((w217165.w568921 hu (swap 1 j.succ)).ne 0) hj
  have key := w996536 hu w
  rw [w217165.w910204] at hi' hj'
  fin_cases i <;> fin_cases j <;> simp [swap_apply_def] at hi' hj' hij <;>
    rcases hi' with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hj' with ⟨c, d⟩ | ⟨c, d⟩ <;>
    first
    | (refine key 0 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)
    | (refine key 1 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)
    | (refine key 2 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)
    | (refine key 3 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)

theorem w383211 : w176095 → w775528 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F),
    w 2 < 1 → v090508 2 w δ → w702175 w δ q → w135607 D w δ q u → ∀ i j : Fin 3,
    w439130.w559789.o153732 D w (w694462 i u) < w439130.w559789.f670928 D w u →
    w439130.w559789.o153732 D w (w694462 j u) < w439130.w559789.f670928 D w u → i = j := by
  intro hG K F _ _ _ _ _ D u hu w δ q h2 hA hF hL i j hi hj
  by_contra hij
  have hR : ∀ σ : Perm (Fin 4), w439130.w559789.w492462 D w δ (u ∘ σ) = w439130.w559789.w492462 D w δ u :=
    (hG.1.2.1 K F D u hu w δ q h2 hA hF).2.1
  have key : ∀ k : Fin 3, w439130.w559789.o153732 D w (w694462 k u) < w439130.w559789.f670928 D w u →
      v081207 w (w694462 k u) < 1 ∨ ∀ a, w (u a) = n746359 w u := by
    intro k hk
    have hs : w439130.w559789.w897359 D (w694462 k u) := w217165.w568921 hu (swap 1 k.succ)
    have hep : w439130.w559789.f670928 D w (w694462 k u) = w439130.w559789.f670928 D w u :=
      w217165.w993674 D w u _
    have ht := hG.1.2.2.2.2.2 K F D (w694462 k u) hs w δ q h2 hA hF
      (w217165.w603939 hR hL (swap 1 k.succ)) (by rw [hep]; exact hk)
    rcases w875063 hs w (fun hn => (ht.2.1 hn).1) with h | h
    · exact Or.inl h
    · refine Or.inr fun a => ?_
      have e := h (swap 1 k.succ a)
      rw [show n746359 w (w694462 k u) = n746359 w u from w217165.w910204 w u _] at e
      simpa only [w694462, Function.comp_apply, swap_apply_self] using e
  rcases key i hi with hsi | w451192
  · rcases key j hj with hsj | w347197
    · exact w575455 hu w hij hsi hsj
    · exact w280631 D w hu.ne w347197 hij hi hj
  · exact w280631 D w hu.ne w451192 hij hi hj

theorem w722106 {F : Type} (u : Fin 4 → F) : w694462 0 u = u := by
  funext i
  simp [w694462]

theorem w604001 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (a b : Fin 4 × Fin 4)
    (h : w439130.w559789.pp D S.w579066 u a.1 a.2 < w439130.w559789.pp D S.w579066 u b.1 b.2) :
    w439130.w559789.pp D (S.w d) u a.1 a.2 < w439130.w559789.pp D (S.w d) u b.1 b.2 := by
  have key : ∀ v : Valuation F Γ, w439130.w559789.pp D v u a.1 a.2 < w439130.w559789.pp D v u b.1 b.2 ↔
      v (u a.1 * u a.2 * v407895 D (u a.1 / u a.2) ^ 7) <
        v (u b.1 * u b.2 * v407895 D (u b.1 / u b.2) ^ 7) := by
    intro v
    unfold w439130.w559789.pp
    have h0 : 0 < n746359 v u :=
      lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hu 0))
        (Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ 0))
    exact div_lt_div_iff_of_pos_right (pow_pos h0 2)
  rw [key] at h ⊢
  exact w217165.w015464 S d h

theorem w445379 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (σ : Perm (Fin 4)) (h : w439130.w559789.o153732 D S.w579066 (u ∘ σ) < w439130.w559789.f670928 D S.w579066 u) :
    w439130.w559789.o153732 D (S.w d) (u ∘ σ) < w439130.w559789.f670928 D (S.w d) u := by
  unfold w439130.w559789.o153732 w439130.w559789.f670928 at h ⊢
  rw [w857672.w497283, w857672.w497283] at h ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.mp h
  rw [max_lt_iff] at hc
  exact lt_of_lt_of_le (max_lt (w604001 S d hu (σ 0, σ 1) c hc.1)
    (w604001 S d hu (σ 2, σ 3) c hc.2))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ c))

theorem w085025 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) (w : Valuation F Γ) (h2 : w 2 < 1) (hs : v081207 w u ≤ w 2) :
    w439130.w559789.o153732 D w u < w439130.w559789.f670928 D w u := by
  have h0 : 0 < n746359 w u :=
    lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hu.ne 0))
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))
  unfold v081207 at hs
  rw [div_le_iff₀ h0] at hs
  rcases min_le_iff.mp hs with h | h
  · exact w767637 hu w h2 h
  · have hA : w439130.w559789.w897359 D (w023256 u) := by
      rw [w217165.w960589]
      exact w217165.w498166 hu _
    have hm : max (w (w023256 u 0)) (w (w023256 u 1)) ≤ w 2 * n746359 w (w023256 u) := by
      rw [w217165.w772227]
      exact h
    have := w767637 hA w h2 hm
    rwa [w217165.w034172, w217165.w960589,
      w217165.w993674] at this

theorem w154119 (hG : w176095) (hQ : w200138) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u)
    (w552858 : w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e)) {B : Set F} (hB : w439130.w559789.v929462 u ⊆ B)
    (C : w280684 D B fun δ q => w606219 D δ q u) (y : C.V) (d0 : (C.S y).Dir)
    (h0 : w439130.w559789.o153732 D ((C.S y).w d0) u < w439130.w559789.f670928 D ((C.S y).w d0) u) :
    w439130.w559789.o153732 D (C.S y).w579066 u < w439130.w559789.f670928 D (C.S y).w579066 u ∧
      ∀ d, w439130.w559789.o153732 D ((C.S y).w d) u < w439130.w559789.f670928 D ((C.S y).w d) u := by
  obtain ⟨q0, w190203⟩ := (w217165.w415805 hG hQ K F D u hu w552858 B hB C y).1
  have w800715 := ((w217165.w415805 hG hQ K F D u hu w552858 B hB C y).2 q0 w190203).1
  obtain ⟨t, ht, -⟩ := C.w928708 y
  have w947021 : Flat u (C.S y) := ((hQ K F D u hu w552858 B hB C).1.2 y).1
  have hz : w381277 D (C.S y).w579066 u := by
    by_contra hn
    have w264725 : ∀ d, ¬ w381277 D ((C.S y).w d) u := by
      by_cases hO : w831674 (C.S y).w579066 u
      · exact (hG.2.2.2.1 K F D u hu (C.S y) q0 (C.q y) ⟨t, ht⟩ w190203 (C.frob y) w800715 hn
          hO).2 w947021
      · exact ((hG.2.2.1 K F D u hu (C.S y) q0 (C.q y) ⟨t, ht⟩ w190203 (C.frob y) w800715 hn
          hO).2 w947021).1
    exact w264725 d0 ⟨0, by rw [w722106]; exact h0⟩
  obtain ⟨j, hj⟩ := hz
  have w080892 := w445379 (C.S y) d0 hu.ne (swap 1 j.succ) hj
  have w387345 := w217165.w487600 (C.S y) d0
  have w415621 := (w217165.w819069 hG hQ K F D u hu w552858 B hB C y d0).1
  have hj0 : j = 0 := w383211 hG K F D u hu ((C.S y).w d0) ((C.S y).δ d0) (C.q y d0) w387345
    ((C.S y).ap d0) (C.frob y d0) w415621 j 0 w080892 (by rw [w722106]; exact h0)
  subst hj0
  rw [w722106] at hj
  refine ⟨hj, fun d => ?_⟩
  have := w445379 (C.S y) d hu.ne 1 (by simpa using hj)
  simpa using this

theorem w317772 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {B : Set F} (C : w280684 D B fun δ q => w606219 D δ q u)
    {y y' : C.V} {d : (C.S y).Dir} {d' : (C.S y').Dir} (hE : C.Edge ⟨y, d⟩ ⟨y', d'⟩)
    (h : w439130.w559789.o153732 D ((C.S y).w d) u < w439130.w559789.f670928 D ((C.S y).w d) u) :
    w439130.w559789.o153732 D ((C.S y').w d') u < w439130.w559789.f670928 D ((C.S y').w d') u := by
  obtain ⟨-, -, len, -, w706548⟩ := C.edge _ _ hE
  have hT : w247807 ((C.S y).w d) ((C.S y').w d')
      (w606219 D ((C.S y).δ d) (C.q y d) u) len := w706548
  unfold w439130.w559789.o153732 w439130.w559789.f670928 at h ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.mp h
  rw [max_lt_iff] at hc
  exact lt_of_lt_of_le (max_lt (w857672.w093812 hT hu (0, 1) c hc.1)
    (w857672.w093812 hT hu (2, 3) c hc.2))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D ((C.S y').w d') u c.1 c.2)
      (Finset.mem_univ c))

theorem w613445 : w176095 → w200138 → w608355 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, v081207 ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ y,
      w439130.w559789.o153732 D (C.S y).w579066 u < w439130.w559789.f670928 D (C.S y).w579066 u ∧
      ∀ d, w439130.w559789.o153732 D ((C.S y).w d) u < w439130.w559789.f670928 D ((C.S y).w d) u := by
  intro hG hQ K F _ _ _ _ _ D u w871936 w552858 B hB C hx y
  obtain ⟨x, d, hxd⟩ := hx
  have w424931 : ∀ a b, (∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) →
      (w439130.w559789.o153732 D (C.S a).w579066 u < w439130.w559789.f670928 D (C.S a).w579066 u ∧
        ∀ e, w439130.w559789.o153732 D ((C.S a).w e) u < w439130.w559789.f670928 D ((C.S a).w e) u) →
      (w439130.w559789.o153732 D (C.S b).w579066 u < w439130.w559789.f670928 D (C.S b).w579066 u ∧
        ∀ e, w439130.w559789.o153732 D ((C.S b).w e) u < w439130.w559789.f670928 D ((C.S b).w e) u) := by
    rintro a b ⟨e, e', hE⟩ ha
    exact w154119 hG hQ w871936 w552858 hB C b e' (w317772 w871936.ne C hE (ha.2 e))
  have w689599 : ∀ a b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) a b →
      (w439130.w559789.o153732 D (C.S a).w579066 u < w439130.w559789.f670928 D (C.S a).w579066 u ∧
        ∀ e, w439130.w559789.o153732 D ((C.S a).w e) u < w439130.w559789.f670928 D ((C.S a).w e) u) →
      (w439130.w559789.o153732 D (C.S b).w579066 u < w439130.w559789.f670928 D (C.S b).w579066 u ∧
        ∀ e, w439130.w559789.o153732 D ((C.S b).w e) u < w439130.w559789.f670928 D ((C.S b).w e) u) := by
    intro a b hab ha
    induction hab with
    | refl => exact ha
    | tail _ hbc ih => exact w424931 _ _ hbc ih
  have w266882 : ∀ b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) C.root b →
      Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) b C.root := by
    intro b hb
    induction hb with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨e, e', hE⟩ := hbc
      exact Relation.ReflTransGen.head ⟨e', e, C.symm _ _ hE⟩ ih
  have hPx := w154119 hG hQ w871936 w552858 hB C x d
    (w085025 w871936 _ (w217165.w487600 (C.S x) d) hxd)
  have w895930 := w689599 x C.root (w266882 x (C.conn x)) hPx
  exact w689599 C.root y (C.conn y) w895930

theorem w177998 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    v407895 D (g * h) = v407895 D g + v407895 D h := by
  unfold v407895
  rw [Derivation.leibniz]
  field_simp
  simp only [smul_eq_mul]
  ring

theorem w039084 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    v407895 D (g / h) = v407895 D g - v407895 D h := by
  have h1 : v407895 D (g / h * h) = v407895 D (g / h) + v407895 D h :=
    w177998 D (div_ne_zero hg hh) hh
  rw [div_mul_cancel₀ g hh] at h1
  rw [h1]; ring

theorem w476355 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (v407895 D (g / h)) = w (v407895 D (h / g)) := by
  rw [w039084 D hg hh, w039084 D hh hg, ← Valuation.map_neg, neg_sub]

theorem w341272 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) : w (v407895 D (a / c)) ≤ max (w (v407895 D (a / b))) (w (v407895 D (b / c))) := by
  have e : v407895 D (a / c) = v407895 D (a / b) + v407895 D (b / c) := by
    rw [w039084 D ha hc, w039084 D ha hb, w039084 D hb hc]; ring
  rw [e]
  exact Valuation.map_add _ _ _

theorem w355367 {a b c : Γ} (hc : c ≠ 0) (h : c * a ≤ c * b) : a ≤ b := by
  have h' : c⁻¹ * (c * a) ≤ c⁻¹ * (c * b) := by gcongr
  rwa [inv_mul_cancel_left₀ hc, inv_mul_cancel_left₀ hc] at h'

theorem w989040 {a b c : Γ} (hc : c ≠ 0) (h : a < b) : c * a < c * b :=
  lt_of_le_of_ne (by gcongr) fun e =>
    h.ne (w355367 hc e.le |>.antisymm (w355367 hc e.ge))

theorem w459990 {a b : Γ} (h : a < b) (n : ℕ) : a ^ (n + 1) < b ^ (n + 1) := by
  have hb : b ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  induction n with
  | zero => simpa using h
  | succ n ih =>
    calc a ^ (n + 1 + 1) = a ^ (n + 1) * a := pow_succ _ _
      _ ≤ b ^ (n + 1) * a := by gcongr
      _ < b ^ (n + 1) * b := w989040 (pow_ne_zero _ hb) h
      _ = b ^ (n + 1 + 1) := (pow_succ _ _).symm

theorem w163525 {a b : Γ} (h : a ^ 7 ≤ b ^ 7) : a ≤ b :=
  not_lt.1 fun hc => not_le.2 (w459990 hc 6) h

theorem w845544 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : w439130.w559789.pp D w u i j = w439130.w559789.pp D w u j i := by
  unfold w439130.w559789.pp
  simp only [Valuation.map_mul, Valuation.map_pow, w476355 D w (hu i) (hu j)]
  rw [mul_comm (w (u i)) (w (u j))]

theorem w368871 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (i : Fin 4) : w439130.w559789.pp D w u i i = 0 := by
  unfold w439130.w559789.pp v407895
  rw [div_self (hu i), Derivation.map_one_eq_zero]
  simp

theorem w897403 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    {i j : Fin 4} (h : ((i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1)) ∨ ((i = 2 ∨ i = 3) ∧ (j = 2 ∨ j = 3))) :
    w439130.w559789.pp D w u i j ≤ w439130.w559789.o153732 D w u := by
  rcases h with ⟨hi | hi, hj | hj⟩ | ⟨hi | hi, hj | hj⟩ <;> subst hi hj <;>
    first
    | (rw [w368871 D w hu]; exact zero_le)
    | exact le_max_left _ _
    | exact le_max_right _ _
    | (rw [w845544 D w hu]; exact le_max_left _ _)
    | (rw [w845544 D w hu]; exact le_max_right _ _)

theorem w364908 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {i k i' k' : Fin 4}
    (hi : w (u i) ≤ w (u i')) (hk : w (u k) ≤ w (u k'))
    (ho : w (v407895 D (u i / u k)) ≤ w (v407895 D (u i' / u k'))) :
    w439130.w559789.pp D w u i k ≤ w439130.w559789.pp D w u i' k' := by
  unfold w439130.w559789.pp
  simp only [Valuation.map_mul, Valuation.map_pow]
  apply div_le_div_of_nonneg_right ?_ zero_le
  gcongr

theorem w425816 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {i j k : Fin 4}
    (h : w (v407895 D (u i / u k)) ≤ w (v407895 D (u i / u j))) :
    w439130.w559789.pp D w u i k * w (u j) ≤ n746359 w u * w439130.w559789.pp D w u i j := by
  unfold w439130.w559789.pp
  simp only [Valuation.map_mul, Valuation.map_pow]
  rw [div_mul_eq_mul_div, mul_div_assoc']
  apply div_le_div_of_nonneg_right ?_ zero_le
  have hk : w (u k) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  calc w (u i) * w (u k) * w (v407895 D (u i / u k)) ^ 7 * w (u j)
      = w (u k) * (w (u i) * w (u j) * w (v407895 D (u i / u k)) ^ 7) := by ac_rfl
    _ ≤ n746359 w u * (w (u i) * w (u j) * w (v407895 D (u i / u j)) ^ 7) := by gcongr

theorem w733049 {x p e s M a : Γ} (h1 : x * a ≤ M * p) (h2 : p < s ^ 2 * e)
    (h3 : s * M ≤ a) (h4 : s ≤ 1) (ha : a ≠ 0) : x < e := by
  by_contra hx
  push Not at hx
  have he : e ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h2
    exact not_lt.2 zero_le h2
  have hae : a * e ≤ M * p := by
    rw [mul_comm a e]
    exact (by gcongr : e * a ≤ x * a).trans h1
  have hM : M ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hae
    exact mul_ne_zero ha he (le_antisymm hae zero_le)
  have key : M * (s ^ 2 * e) ≤ M * p :=
    calc M * (s ^ 2 * e) = (s * M) * (s * e) := by rw [pow_two]; ac_rfl
      _ ≤ a * (1 * e) := by gcongr
      _ ≤ M * p := by rw [one_mul]; exact hae
  exact not_le.2 h2 (w355367 hM key)

theorem w338248 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    {i i0 k w450000 : Fin 4} {s : Γ}
    (hpi : w439130.w559789.pp D w u i i0 < s ^ 2 * w439130.w559789.f670928 D w u)
    (hpk : w439130.w559789.pp D w u k w450000 < s ^ 2 * w439130.w559789.f670928 D w u)
    (hia : w (u i) ≤ w (u i0)) (w777486 : w (u k) ≤ w (u w450000))
    (hsa : s * n746359 w u ≤ w (u i0)) (w718680 : s * n746359 w u ≤ w (u w450000)) (hs1 : s ≤ 1) :
    w439130.w559789.pp D w u i k < w439130.w559789.f670928 D w u ∨
      w439130.w559789.pp D w u i k ≤ w439130.w559789.pp D w u i0 w450000 := by
  have t1 := w341272 D w (hu i) (hu i0) (hu k)
  have t2 := w341272 D w (hu i0) (hu w450000) (hu k)
  rcases le_max_iff.1 t1 with h1 | h1
  · exact Or.inl (w733049 (w425816 D w u h1) hpi hsa hs1
      ((Valuation.ne_zero_iff w).2 (hu i0)))
  · rcases le_max_iff.1 (h1.trans t2) with h2 | h2
    · exact Or.inr (w364908 D w u hia w777486 h2)
    · left
      rw [w845544 D w hu i k]
      have h3 : w (v407895 D (u k / u i)) ≤ w (v407895 D (u k / u w450000)) := by
        rw [w476355 D w (hu k) (hu i), w476355 D w (hu k) (hu w450000)]
        exact h2
      exact w733049 (w425816 D w u h3) hpk w718680 hs1
        ((Valuation.ne_zero_iff w).2 (hu w450000))

theorem w137445 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {j w271445 : Fin 4} {s L : Γ}
    (hj : w (u j) = w (u w271445)) (hc : w (u w271445) ≠ 0) (hs : s * n746359 w u ≤ w (u w271445)) (hs1 : s ≤ 1)
    (hlt : w439130.w559789.pp D w u w271445 j < s ^ 2 * (s * L ^ 7)) : w (v407895 D (u w271445 / u j)) < L := by
  by_contra hx
  push Not at hx
  have hM : n746359 w u ≠ 0 := fun h =>
    hc (le_antisymm ((Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ w271445)).trans
      h.le) zero_le)
  have hpp : s ^ 2 * w (v407895 D (u w271445 / u j)) ^ 7 ≤ w439130.w559789.pp D w u w271445 j := by
    unfold w439130.w559789.pp
    simp only [Valuation.map_mul, Valuation.map_pow, hj]
    rw [le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hM))]
    calc s ^ 2 * w (v407895 D (u w271445 / u j)) ^ 7 * n746359 w u ^ 2
        = (s * n746359 w u) * (s * n746359 w u) * w (v407895 D (u w271445 / u j)) ^ 7 := by
          rw [pow_two, pow_two]; ac_rfl
      _ ≤ w (u w271445) * w (u w271445) * w (v407895 D (u w271445 / u j)) ^ 7 := by gcongr
  have h7 : s ^ 2 * (s * L ^ 7) ≤ s ^ 2 * w (v407895 D (u w271445 / u j)) ^ 7 := by
    gcongr
    calc s * L ^ 7 ≤ 1 * L ^ 7 := by gcongr
      _ = L ^ 7 := one_mul _
      _ ≤ _ := by gcongr
  exact not_le.2 hlt (h7.trans hpp)

theorem w476662 (a b L : Γ) :
    a * b * L ^ 7 / max a b ^ 2 = min a b / max a b * L ^ 7 := by
  rcases eq_or_ne (max a b) 0 with hM | hM
  · rw [hM]; simp
  rw [div_eq_iff (pow_ne_zero 2 hM), ← min_mul_max a b]
  calc min a b * max a b * L ^ 7 = (min a b / max a b * max a b) * (max a b * L ^ 7) := by
        rw [div_mul_cancel₀ _ hM]; ac_rfl
    _ = min a b / max a b * L ^ 7 * max a b ^ 2 := by rw [pow_two]; ac_rfl

theorem w315268 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∃ i0 : Fin 4, (i0 = 0 ∨ i0 = 1) ∧ w859662 w u 1 = u i0 ∧ w (u 0) ≤ w (u i0) ∧
      w (u 1) ≤ w (u i0) := by
  by_cases h : w (u 1) < w (u 0)
  · refine ⟨0, Or.inl rfl, ?_, le_rfl, h.le⟩
    rw [w859662, if_pos h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]
  · refine ⟨1, Or.inr rfl, ?_, not_lt.1 h, le_rfl⟩
    rw [w859662, if_neg h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]

theorem w615643 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∃ w450000 : Fin 4, (w450000 = 2 ∨ w450000 = 3) ∧ w859662 w u 3 = u w450000 ∧ w (u 2) ≤ w (u w450000) ∧
      w (u 3) ≤ w (u w450000) := by
  by_cases h : w (u 3) < w (u 2)
  · refine ⟨2, Or.inl rfl, ?_, le_rfl, h.le⟩
    rw [w859662, if_pos h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]
  · refine ⟨3, Or.inr rfl, ?_, not_lt.1 h, le_rfl⟩
    rw [w859662, if_neg h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]

theorem w693916 : w176095 → w775528 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F),
    w 2 < 1 → v090508 2 w δ → w702175 w δ q → w135607 D w δ q u →
    w439130.w559789.o153732 D w u < w439130.w559789.f670928 D w u →
    w (lam D (w859662 w u)) ≠ 0 ∧
    (∀ i k : Fin 4, (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      w (u 0) ≤ w (u i) → w (u 1) ≤ w (u i) → w (u 2) ≤ w (u k) → w (u 3) ≤ w (u k) →
      w (v407895 D (u i / u k)) = w (lam D (w859662 w u))) ∧
    w439130.w559789.f670928 D w u = v081207 w u * w (lam D (w859662 w u)) ^ 7 ∧
    w439130.w559789.w492462 D w δ u ≤ v081207 w u ^ 28 * w (lam D (w859662 w u)) ^ 98 := by
  intro hG K F _ _ _ _ _ D u hu w δ q h2 w626069 w617340 w285542 hnn
  obtain ⟨w857782, w944431, w828013⟩ := hG.1.2.2.2.2.2 K F D u hu w δ q h2 w626069 w617340 w285542 hnn
  have w713276 := hu.ne
  obtain ⟨i0, w802658, hs1, w671926, hA1⟩ := w315268 w u
  obtain ⟨w450000, w532320, w874173, w347809, w789047⟩ := w615643 w u
  have w605702 : lam D (w859662 w u) = v407895 D (u i0 / u w450000) := by
    show v407895 D (w859662 w u 1 / w859662 w u 3) = _
    rw [hs1, w874173]
  rw [w605702]
  have ha0 : w (u i0) ≠ 0 := (Valuation.ne_zero_iff w).2 (w713276 i0)
  have w055743 : w (u w450000) ≠ 0 := (Valuation.ne_zero_iff w).2 (w713276 w450000)
  have w293259 : max (w (u 0)) (w (u 1)) = w (u i0) :=
    le_antisymm (max_le w671926 hA1) (by rcases w802658 with h | h <;> rw [h] <;> simp)
  have w128292 : max (w (u 2)) (w (u 3)) = w (u w450000) :=
    le_antisymm (max_le w347809 w789047) (by rcases w532320 with h | h <;> rw [h] <;> simp)
  have hM : n746359 w u = max (w (u i0)) (w (u w450000)) := by
    rw [← w293259, ← w128292]
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i <;> simp
    · have h : ∀ i, w (u i) ≤ n746359 w u := fun i =>
        Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
      exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))
  have w966373 : n746359 w u ≠ 0 := by
    rw [hM]; exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha0) (le_max_left _ _))
  have w890153 : v081207 w u = min (w (u i0)) (w (u w450000)) / n746359 w u := by
    unfold v081207; rw [w293259, w128292]
  have w534593 : min (w (u i0)) (w (u w450000)) ≠ 0 := by
    rcases min_choice (w (u i0)) (w (u w450000)) with h | h <;> rw [h] <;> assumption
  have hsa : v081207 w u * n746359 w u ≤ w (u i0) := by
    rw [w890153, div_mul_cancel₀ _ w966373]; exact min_le_left _ _
  have w718680 : v081207 w u * n746359 w u ≤ w (u w450000) := by
    rw [w890153, div_mul_cancel₀ _ w966373]; exact min_le_right _ _
  have w721173 : v081207 w u ≤ 1 := by
    rw [w890153, div_le_iff₀ (zero_lt_iff.2 w966373), one_mul, hM]; exact min_le_max
  have hsne : v081207 w u ≠ 0 := by rw [w890153]; exact div_ne_zero w534593 w966373
  have w921997 : ∀ i k, w (u i) = w (u i0) → w (u k) = w (u w450000) →
      w439130.w559789.pp D w u i k = v081207 w u * w (v407895 D (u i / u k)) ^ 7 := by
    intro i k hi hk
    unfold w439130.w559789.pp
    simp only [Valuation.map_mul, Valuation.map_pow, hi, hk]
    rw [w890153, hM]
    exact w476662 _ _ _
  have w069362 : ∀ i, (i = 0 ∨ i = 1) → w (u i) ≤ w (u i0) := by
    rintro i (h | h) <;> rw [h] <;> assumption
  have w037248 : ∀ k, (k = 2 ∨ k = 3) → w (u k) ≤ w (u w450000) := by
    rintro k (h | h) <;> rw [h] <;> assumption
  have w652731 : ∀ i k, (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      w439130.w559789.pp D w u i k < w439130.w559789.f670928 D w u ∨
        w439130.w559789.pp D w u i k ≤ w439130.w559789.pp D w u i0 w450000 := fun i k hi hk =>
    w338248 D w w713276
      (lt_of_le_of_lt (w897403 D w w713276 (Or.inl ⟨hi, w802658⟩)) w857782)
      (lt_of_le_of_lt (w897403 D w w713276 (Or.inr ⟨hk, w532320⟩)) w857782)
      (w069362 i hi) (w037248 k hk) hsa w718680 w721173
  have w286148 : ∀ j : Fin 4, (j = 0 ∨ j = 1) ∨ (j = 2 ∨ j = 3) := by decide
  have w264725 : ∀ c : Fin 4 × Fin 4, w439130.w559789.pp D w u c.1 c.2 < w439130.w559789.f670928 D w u ∨
      w439130.w559789.pp D w u c.1 c.2 ≤ w439130.w559789.pp D w u i0 w450000 := by
    rintro ⟨i, k⟩
    rcases w286148 i with hi | hi <;> rcases w286148 k with hk | hk
    · exact Or.inl (lt_of_le_of_lt (w897403 D w w713276 (Or.inl ⟨hi, hk⟩)) hnn)
    · exact w652731 i k hi hk
    · rw [w845544 D w w713276]; exact w652731 k i hk hi
    · exact Or.inl (lt_of_le_of_lt (w897403 D w w713276 (Or.inr ⟨hi, hk⟩)) hnn)
  have hep : w439130.w559789.f670928 D w u = w439130.w559789.pp D w u i0 w450000 := by
    apply le_antisymm
    · obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun c : Fin 4 × Fin 4 => w439130.w559789.pp D w u c.1 c.2)
      have hc' : w439130.w559789.f670928 D w u = w439130.w559789.pp D w u c.1 c.2 := hc
      rcases w264725 c with h | h
      · rw [hc'] at h; exact absurd h (lt_irrefl _)
      · rw [hc']; exact h
    · exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D w u c.1 c.2)
        (Finset.mem_univ (i0, w450000))
  have w358315 : w439130.w559789.f670928 D w u = v081207 w u * w (v407895 D (u i0 / u w450000)) ^ 7 := by
    rw [hep]; exact w921997 i0 w450000 rfl rfl
  have hL : w (v407895 D (u i0 / u w450000)) ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num), mul_zero] at w358315
    rw [w358315] at hnn
    exact not_lt.2 zero_le hnn
  refine ⟨hL, ?_, w358315, ?_⟩
  · intro i k hi hk h0 h1 h2' w977972
    have hia : w (u i) = w (u i0) :=
      le_antisymm (w069362 i hi) (by rcases w802658 with h | h <;> rw [h] <;> assumption)
    have w777486 : w (u k) = w (u w450000) :=
      le_antisymm (w037248 k hk) (by rcases w532320 with h | h <;> rw [h] <;> assumption)
    apply le_antisymm
    · apply w163525
      apply w355367 hsne
      rw [← w921997 i k hia w777486, ← w358315]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D w u c.1 c.2)
        (Finset.mem_univ (i, k))
    · have hx : w (v407895 D (u i0 / u i)) < w (v407895 D (u i0 / u w450000)) := by
        apply w137445 D w u hia ha0 hsa w721173
        rw [← w358315]
        exact lt_of_le_of_lt (w897403 D w w713276 (Or.inl ⟨w802658, hi⟩)) w857782
      have hy : w (v407895 D (u w450000 / u k)) < w (v407895 D (u i0 / u w450000)) := by
        apply w137445 D w u w777486 w055743 w718680 w721173
        rw [← w358315]
        exact lt_of_le_of_lt (w897403 D w w713276 (Or.inr ⟨w532320, hk⟩)) w857782
      have t1 := w341272 D w (w713276 i0) (w713276 i) (w713276 w450000)
      have t2 := w341272 D w (w713276 i) (w713276 k) (w713276 w450000)
      rw [w476355 D w (w713276 k) (w713276 w450000)] at t2
      rcases le_max_iff.1 t1 with h | h
      · exact absurd hx (not_lt.2 h)
      · rcases le_max_iff.1 (h.trans t2) with h' | h'
        · exact h'
        · exact absurd hy (not_lt.2 h')
  · have hR : w439130.w559789.w492462 D w δ u ≤ (v081207 w u * w439130.w559789.f670928 D w u) ^ 14 := by
      by_cases hN : w439130.w559789.w623087 D w u
      · obtain ⟨hR, hjs, -, -⟩ := w828013 hN
        rw [hR]
        calc (v081207 w u * w439130.w559789.f670928 D w u) ^ 6 * w439130.w559789.w541482 D w δ u ^ 8
            ≤ (v081207 w u * w439130.w559789.f670928 D w u) ^ 6 * (v081207 w u * w439130.w559789.f670928 D w u) ^ 8 := by
              gcongr
          _ = (v081207 w u * w439130.w559789.f670928 D w u) ^ 14 := by rw [← pow_add]
      · exact ((w944431 hN).2).le
    rw [w358315] at hR
    refine hR.trans (le_of_eq ?_)
    rw [← mul_assoc, ← pow_two, mul_pow, ← pow_mul, ← pow_mul]

theorem w428605 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b : F} {s N L : Γ}
    (hab : w a = w b) (hs1 : s ≤ 1) (w718680 : s ≤ w b / N)
    (h : w (a * b * v407895 D (a / b) ^ 7) / N ^ 2 < s ^ 2 * (s * L ^ 7)) :
    w (v407895 D (a / b)) < L := by
  by_contra hc
  push Not at hc
  have e : w (a * b * v407895 D (a / b) ^ 7) / N ^ 2 = (w b / N) ^ 2 * w (v407895 D (a / b)) ^ 7 := by
    rw [map_mul, map_mul, map_pow, hab]
    simp only [div_eq_mul_inv, pow_two, mul_inv]
    ac_rfl
  have h1 : s ^ 2 * (s * L ^ 7) ≤ (w b / N) ^ 2 * L ^ 7 :=
    mul_le_mul' (pow_le_pow_left' w718680 2) (mul_le_of_le_one_left' hs1)
  have h2 : (w b / N) ^ 2 * L ^ 7 ≤ (w b / N) ^ 2 * w (v407895 D (a / b)) ^ 7 :=
    mul_le_mul_right (pow_le_pow_left' hc 7) _
  rw [e] at h
  exact absurd (h.trans_le (h1.trans h2)) (lt_irrefl _)

theorem w121359 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    {X : Γ} (hX : X ≠ 0) (ht : S.w579066 a = S.w579066 b → S.w579066 (v407895 D (a / b)) < X) :
    S.w579066 (v407895 D ((if S.w579066 b < S.w579066 a then a else b) /
      (if S.w d b < S.w d a then a else b))) < X := by
  have h0 : (0 : Γ) < X := zero_lt_iff.2 hX
  have w547274 : ∀ g : F, g ≠ 0 → S.w579066 (v407895 D (g / g)) < X := by
    intro g hg
    rw [div_self hg]
    simp [v407895, h0]
  by_cases h1 : S.w579066 b < S.w579066 a
  · rw [if_pos h1, if_pos (w217165.w484377 S d h1)]
    exact w547274 a ha
  · rw [if_neg h1]
    by_cases h2 : S.w d b < S.w d a
    · rw [if_pos h2]
      have hab : S.w579066 a = S.w579066 b :=
        le_antisymm (not_lt.1 h1) (w008768 S d h2.le)
      have e : v407895 D (b / a) = -v407895 D (a / b) := by
        rw [w217165.w860598 hb ha, w217165.w860598 ha hb]
        ring
      rw [e, Valuation.map_neg]
      exact ht hab
    · rw [if_neg h2]
      exact w547274 b hb


theorem w034625 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (h0 : u 0 ≠ 0) :
    v081207 w u ≤ 1 ∧ v081207 w u ≤ max (w (u 0)) (w (u 1)) / n746359 w u ∧
      v081207 w u ≤ max (w (u 2)) (w (u 3)) / n746359 w u := by
  have hN : n746359 w u ≠ 0 := by
    intro hN
    have h := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    change w (u 0) ≤ n746359 w u at h
    rw [hN] at h
    exact (Valuation.ne_zero_iff _).2 h0 (le_antisymm h zero_le)
  have h1 : v081207 w u ≤ max (w (u 0)) (w (u 1)) / n746359 w u :=
    w217165.w699676 _ (min_le_left _ _)
  refine ⟨h1.trans ?_, h1, w217165.w699676 _ (min_le_right _ _)⟩
  calc max (w (u 0)) (w (u 1)) / n746359 w u ≤ n746359 w u / n746359 w u := by
        apply w217165.w699676
        rw [w217165.w842862]
        exact le_max_left _ _
    _ = 1 := div_self hN

theorem w152473 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (u : Fin 4 → F) (w713276 : ∀ i, u i ≠ 0)
    (hL : S.w579066 (lam D (w859662 S.w579066 u)) ≠ 0)
    (w254759 : S.w579066 (u 0) = S.w579066 (u 1) → S.w579066 (v407895 D (u 0 / u 1)) < S.w579066 (lam D (w859662 S.w579066 u)))
    (h23 : S.w579066 (u 2) = S.w579066 (u 3) → S.w579066 (v407895 D (u 2 / u 3)) < S.w579066 (lam D (w859662 S.w579066 u))) :
    S.w d (lam D (w859662 S.w579066 u)) = S.w d (lam D (w859662 (S.w d) u)) := by
  obtain ⟨-, a1, -, a3⟩ := w217165.w196783 S.w579066 u
  obtain ⟨-, w747348, -, w462446⟩ := w217165.w196783 (S.w d) u
  have s1 := w121359 S d (w713276 0) (w713276 1) hL w254759
  have w624511 := w121359 S d (w713276 2) (w713276 3) hL h23
  rw [← a1, ← w747348] at s1
  rw [← a3, ← w462446] at w624511
  have nz := w217165.w071637 S.w579066 u w713276
  have w846338 := w217165.w071637 (S.w d) u w713276
  have key : lam D (w859662 (S.w d) u) = lam D (w859662 S.w579066 u) -
      (v407895 D (w859662 S.w579066 u 1 / w859662 (S.w d) u 1) - v407895 D (w859662 S.w579066 u 3 / w859662 (S.w d) u 3)) := by
    simp only [lam]
    rw [w217165.w860598 (w846338 1) (w846338 3),
      w217165.w860598 (nz 1) (nz 3),
      w217165.w860598 (nz 1) (w846338 1),
      w217165.w860598 (nz 3) (w846338 3)]
    ring
  have hE := w217165.w484377 S d (Valuation.map_sub_lt _ s1 w624511)
  rw [key, Valuation.map_sub_eq_of_lt_left _ hE]

theorem w475684 {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F}
    (hT : ∀ g ∈ T, (w g ≤ 1 ↔ w' g ≤ 1)) {a b : F} (hb : b ≠ 0) (hm : a / b ∈ T)
    (h : w a ≤ w b) : w' a ≤ w' b := by
  have h1 : w (a / b) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb))]
    exact h
  have h2 := (hT _ hm).1 h1
  rwa [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb))] at h2

theorem w777117 : w176095 → w200138 → w608355 fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, w439130.w559789.o153732 D (C.S y).w579066 u < w439130.w559789.f670928 D (C.S y).w579066 u ∧
      ∀ d, w439130.w559789.o153732 D ((C.S y).w d) u < w439130.w559789.f670928 D ((C.S y).w d) u) →
    (∀ y d, (C.S y).w d (lam D (w859662 (C.S y).w579066 u)) = (C.S y).w d (lam D (w859662 ((C.S y).w d) u))) ∧
    ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ w606219 D ((C.S y).δ d) (C.q y d) u,
      (C.S y).w d h = (C.S y).w d (lam D (w859662 (C.S y).w579066 u)) ∧
      (C.S y').w d' h = (C.S y').w d' (lam D (w859662 (C.S y').w579066 u)) := by
  intro hG hQ K F _ _ _ _ _ D u w871936 w552858 B hB C hz
  have w713276 := w871936.ne
  have w664087 := hG.1.2.2.2.2.2
  have first : ∀ y d, (C.S y).w d (lam D (w859662 (C.S y).w579066 u)) =
      (C.S y).w d (lam D (w859662 ((C.S y).w d) u)) := by
    intro y d
    obtain ⟨⟨q0, w190203⟩, w800715⟩ := w217165.w415805 hG hQ K F D u w871936 w552858 B hB C y
    have w285542 := (w800715 q0 w190203).1
    have w387345 : (C.S y).w579066 2 < 1 := w217165.w139478 (C.S y)
    have hnn := (hz y).1
    have hT := (w664087 K F D u w871936 (C.S y).w579066 (C.S y).δ0 q0 w387345 (C.S y).w121116 w190203 w285542 hnn).1
    obtain ⟨hL, -, hep, -⟩ :=
      w693916 hG K F D u w871936 (C.S y).w579066 (C.S y).δ0 q0 w387345 (C.S y).w121116 w190203 w285542 hnn
    rw [hep] at hT
    obtain ⟨hs1, hsa, w718680⟩ := w034625 (C.S y).w579066 u (w713276 0)
    apply w152473 (C.S y) d u w713276 hL
    · intro ht
      refine w428605 D _ ht hs1 (hsa.trans_eq (by rw [ht, max_self])) ?_
      exact lt_of_le_of_lt (le_max_left _ _) hT
    · intro ht
      refine w428605 D _ ht hs1 (w718680.trans_eq (by rw [ht, max_self])) ?_
      exact lt_of_le_of_lt (le_max_right _ _) hT
  refine ⟨first, ?_⟩
  have w776185 : ∀ y (d : (C.S y).Dir) (i k : Fin 4), (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      (C.S y).w d (u 0) ≤ (C.S y).w d (u i) → (C.S y).w d (u 1) ≤ (C.S y).w d (u i) →
      (C.S y).w d (u 2) ≤ (C.S y).w d (u k) → (C.S y).w d (u 3) ≤ (C.S y).w d (u k) →
      (C.S y).w d (v407895 D (u i / u k)) = (C.S y).w d (lam D (w859662 (C.S y).w579066 u)) ∧
        (C.S y).w d (v407895 D (u i / u k)) ≠ 0 := by
    intro y d i k hi hk h0 h1 h2 h3
    have w387345 : (C.S y).w d 2 < 1 := by
      rw [w217165.w555615]
      exact w217165.w139478 _
    obtain ⟨hL, hom, -, -⟩ := w693916 hG K F D u w871936 ((C.S y).w d) ((C.S y).δ d) (C.q y d)
      w387345 ((C.S y).ap d) (C.frob y d)
      (w217165.w819069 hG hQ K F D u w871936 w552858 B hB C y d).1 ((hz y).2 d)
    have e := hom i k hi hk h0 h1 h2 h3
    exact ⟨e.trans (first y d).symm, e ▸ hL⟩
  intro y d y' d' he
  obtain ⟨-, -, w872162, -, hE⟩ := C.edge ⟨y, d⟩ ⟨y', d'⟩ he
  have mem : ∀ i j : Fin 4, u j / u i ∈ w606219 D ((C.S y).δ d) (C.q y d) u := fun i j =>
    w434295 (w823056 (w692094 (w505528 D _ u j j j).2.1)
      (w692094 (w505528 D _ u i i i).2.1)) (by norm_num)
      (div_ne_zero (w713276 j) (w713276 i))
  have tr : ∀ i j : Fin 4, (C.S y).w d (u j) ≤ (C.S y).w d (u i) →
      (C.S y').w d' (u j) ≤ (C.S y').w d' (u i) := fun i j h =>
    w475684 (fun g hg => (hE g hg).2.2) (w713276 i) (mem i j) h
  have go : ∀ i k : Fin 4, (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      (C.S y).w d (u 0) ≤ (C.S y).w d (u i) → (C.S y).w d (u 1) ≤ (C.S y).w d (u i) →
      (C.S y).w d (u 2) ≤ (C.S y).w d (u k) → (C.S y).w d (u 3) ≤ (C.S y).w d (u k) →
      ∃ h ∈ w606219 D ((C.S y).δ d) (C.q y d) u,
        (C.S y).w d h = (C.S y).w d (lam D (w859662 (C.S y).w579066 u)) ∧
        (C.S y').w d' h = (C.S y').w d' (lam D (w859662 (C.S y').w579066 u)) := by
    intro i k hi hk h0 h1 h2 h3
    obtain ⟨e, ne⟩ := w776185 y d i k hi hk h0 h1 h2 h3
    refine ⟨v407895 D (u i / u k), w434295
      (w692094 (w505528 D _ u i k k).2.2.2.1) (by norm_num)
      ((Valuation.ne_zero_iff _).1 ne), e, ?_⟩
    exact (w776185 y' d' i k hi hk (tr _ _ h0) (tr _ _ h1) (tr _ _ h2) (tr _ _ h3)).1
  rcases le_total ((C.S y).w d (u 0)) ((C.S y).w d (u 1)) with w254759 | w254759 <;>
    rcases le_total ((C.S y).w d (u 2)) ((C.S y).w d (u 3)) with h23 | h23
  · exact go 1 3 (Or.inr rfl) (Or.inr rfl) w254759 le_rfl h23 le_rfl
  · exact go 1 2 (Or.inr rfl) (Or.inl rfl) w254759 le_rfl le_rfl h23
  · exact go 0 3 (Or.inl rfl) (Or.inr rfl) le_rfl w254759 h23 le_rfl
  · exact go 0 2 (Or.inl rfl) (Or.inl rfl) le_rfl w254759 le_rfl h23

def w414941 {F : Type} [Field F] (N : ℕ) (L : List F) (g : F) : Prop :=
  ∃ e : Fin L.length → ℤ, (∀ i, |e i| ≤ N) ∧ (∀ i, L.get i = 0 → e i = 0) ∧
    g = ∏ i, L.get i ^ e i

theorem w871173 {F : Type} [Field F] {N : ℕ} {L : List F} {g : F}
    (h : w414941 N L g) : g ∈ w111896 N L := by
  obtain ⟨e, he, -, hg⟩ := h
  exact ⟨e, he, hg⟩

theorem w888967 {F : Type} [Field F] {a b : ℕ} {L : List F} {g : F} (hab : a ≤ b)
    (h : w414941 a L g) : w414941 b L g := by
  obtain ⟨e, he, hz, hg⟩ := h
  exact ⟨e, fun i => (he i).trans (by exact_mod_cast hab), hz, hg⟩

theorem w565538 {F : Type} [Field F] {L : List F} {x : F} (hx : x ∈ L) (h0 : x ≠ 0) :
    w414941 1 L x := by
  obtain ⟨n, hn⟩ := List.mem_iff_get.1 hx
  refine ⟨Pi.single n 1, fun i => ?_, fun i hi => ?_, ?_⟩
  · by_cases h : i = n
    · subst h; simp
    · simp [h]
  · by_cases h : i = n
    · subst h; exact absurd (hn ▸ hi) h0
    · simp [h]
  · rw [Fintype.prod_eq_single n (fun i hi => by simp [hi]), ← hn]
    simp

theorem w220975 {F : Type} [Field F] {a b : ℕ} {L : List F} {g h : F}
    (hg : w414941 a L g) (hh : w414941 b L h) : w414941 (a + b) L (g * h) := by
  obtain ⟨e, he, hz, rfl⟩ := hg
  obtain ⟨f, hf, hz', rfl⟩ := hh
  refine ⟨e + f, fun i => ?_, fun i hi => by simp [hz i hi, hz' i hi], ?_⟩
  · simp only [Pi.add_apply]
    push_cast
    exact (abs_add_le _ _).trans (add_le_add (he i) (hf i))
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h0 : L.get i = 0
    · simp [hz i h0, hz' i h0]
    · rw [Pi.add_apply, zpow_add₀ h0]

theorem w037521 {F : Type} [Field F] {a : ℕ} {L : List F} {g : F}
    (hg : w414941 a L g) : w414941 a L g⁻¹ := by
  obtain ⟨e, he, hz, rfl⟩ := hg
  refine ⟨-e, fun i => by simpa [abs_neg] using he i, fun i hi => by simp [hz i hi], ?_⟩
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.neg_apply, zpow_neg]

theorem w749102 {F : Type} [Field F] {a b : ℕ} {L : List F} {g h : F}
    (hg : w414941 a L g) (hh : w414941 b L h) : w414941 (a + b) L (g / h) := by
  rw [div_eq_mul_inv]
  exact w220975 hg (w037521 hh)

theorem w976821 {F : Type} [Field F] {a : ℕ} {L : List F} {g : F}
    (hg : w414941 a L g) (n : ℕ) : w414941 (n * a) L (g ^ n) := by
  induction n with
  | zero => exact ⟨0, fun i => by simp, fun i _ => rfl, by simp⟩
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact w220975 ih hg

theorem w543145 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i : Fin 4) : u i ∈ w439130.w559789.w083519 D δ u := by
  simp only [w439130.w559789.w083519, List.mem_append, List.mem_cons, List.mem_ofFn]
  exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))

theorem w175319 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) : v407895 D (u i / u j) ∈ w439130.w559789.w083519 D δ u := by
  simp only [w439130.w559789.w083519, List.mem_append, List.mem_cons, List.mem_ofFn, List.mem_flatMap,
    List.mem_finRange, true_and]
  exact Or.inl (Or.inr ⟨i, Or.inl (Or.inr ⟨j, rfl⟩)⟩)

theorem w262048 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) : w793085 D δ u ∈ w439130.w559789.w083519 D δ u := by
  simp only [w439130.w559789.w083519, List.mem_append, List.mem_ofFn]
  exact Or.inr ⟨0, rfl⟩

theorem w925671 : w875373 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, w217165.w165922]
  simp

theorem w461629 {x : Γ} (hx : w553964 x = 0) (h : x ≤ 1) : 0 ≤ w875373 x := by
  by_cases h0 : x = 0
  · rw [h0]; simp [w875373]
  unfold w553964 at hx
  unfold w875373
  rw [dif_neg h0] at hx ⊢
  rw [← WithZero.coe_unzero h0, ← WithZero.coe_one, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  simp at h
  rcases h with h | ⟨_, h⟩
  · linarith
  · linarith

theorem w028924 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w875373 (a * b) = w875373 a + w875373 b :=
  (w217165.w576051 ha hb).2

theorem w317750 {a : Γ} (ha : a ≠ 0) : w875373 a⁻¹ = -w875373 a := by
  have h := w028924 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, w925671] at h
  linarith

theorem w319878 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w875373 (a / b) = w875373 a - w875373 b := by
  rw [div_eq_mul_inv, w028924 ha (inv_ne_zero hb), w317750 hb]
  ring

theorem w311758 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w875373 (a ^ n) = n * w875373 a := by
  induction n with
  | zero => rw [pow_zero, w925671]; simp
  | succ n ih =>
    rw [pow_succ, w028924 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem w467638 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {B : Set F} (hB : w439130.w559789.v929462 u ⊆ B) (S : v895175 2 K F D)
    (w914363 : F → F) (d : S.Dir) (h : w464291 S w914363 B d) (w' : Valuation F Γ) :
    0 ≤ w875373 (S.w d (lam D (w859662 w' u))) := by
  obtain ⟨R, hR, w797648⟩ := h
  obtain ⟨a, ha⟩ : ∃ i, w859662 w' u 1 = u i := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ i, w859662 w' u 3 = u i := ⟨_, rfl⟩
  have hl : lam D (w859662 w' u) = D (u a / u b) * (u b / u a) := by
    rw [show lam D (w859662 w' u) = D (w859662 w' u 1 / w859662 w' u 3) / (w859662 w' u 1 / w859662 w' u 3) from rfl,
      ha, hb, div_eq_mul_inv (D _), inv_div]
  have mem : ∀ i, u i ∈ R ∧ (u i)⁻¹ ∈ R := fun i => hR (u i) (hB (Or.inl ⟨i, rfl⟩))
  have hU : u a / u b ∈ R := by rw [div_eq_mul_inv]; exact R.mul_mem (mem a).1 (mem b).2
  have hU' : u b / u a ∈ R := by rw [div_eq_mul_inv]; exact R.mul_mem (mem b).1 (mem a).2
  have w633280 : lam D (w859662 w' u) ∈ R := by rw [hl]; exact R.mul_mem (w797648 _ hU).1 hU'
  exact (w797648 _ w633280).2.2.2

theorem w636549 (hG : w176095) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (w871936 : w439130.w559789.w897359 D u)
    (w552858 : w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e)) {w : Valuation F Γ} {δ q : F → F}
    (h2 : w 2 < 1) (hap : v090508 2 w δ) (hfr : w702175 w δ q) (w800715 : w135607 D w δ q u)
    (hnn : w439130.w559789.o153732 D w u < w439130.w559789.f670928 D w u) (w947021 : w875373 (w439130.w559789.w492462 D w δ u) = 0)
    (v : Valuation F Γ) (w573381 : w877358 K v) (ht : ∃ t, w875373 (v t) = 1)
    (hD : ∀ g, D g ≠ 0 → (0 ≤ w875373 (v g) → 0 ≤ w875373 (v (D g))) ∧ -1 ≤ w875373 (v (D g)) - w875373 (v g))
    (hT : ∀ g ∈ w606219 D δ q u, w875373 (w g) = w875373 (v g) ∧ (w g ≤ 1 → v g ≤ 1)) :
    0 ≤ w875373 (w (lam D (w859662 w u))) := by
  have w713276 := w871936.ne
  have hQ : ∀ {N : ℕ} {g : F}, w414941 N (w439130.w559789.w083519 D δ u ++
      (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => v139093 D δ q (u ∘ σ)) g →
      N ≤ 400 → g ∈ w606219 D δ q u := fun h hN => w871173 (w888967 hN h)
  have w395157 : ∀ i, w414941 1 (w439130.w559789.w083519 D δ u ++
      (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => v139093 D δ q (u ∘ σ)) (u i) :=
    fun i => w565538 (List.mem_append_left _ (w543145 D δ u i)) (w713276 i)
  have w026853 : ∀ i j, u i / u j ∈ w606219 D δ q u := fun i j =>
    hQ (w749102 (w395157 i) (w395157 j)) (by norm_num)
  have w136275 : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun h => (Valuation.ne_zero_iff w).2 h
  have w127435 : ∀ {x : F}, x ≠ 0 → v x ≠ 0 := fun h => (Valuation.ne_zero_iff v).2 h
  obtain ⟨a, ha⟩ : ∃ i, w859662 w u 1 = u i := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ i, w859662 w u 3 = u i := ⟨_, rfl⟩
  have w605702 : lam D (w859662 w u) = v407895 D (u a / u b) := by
    rw [show lam D (w859662 w u) = v407895 D (w859662 w u 1 / w859662 w u 3) from rfl, ha, hb]
  obtain ⟨w941567, -, hep, -⟩ := w693916 hG K F D u w871936 w δ q h2 hap hfr w800715 hnn
  rw [w605702] at w941567 hep ⊢
  have w835017 : w439130.w559789.w492462 D w δ u ≠ 0 := (hG.1.2.1 K F D u w871936 w δ q h2 hap hfr).1
  have w664087 := hG.1.2.2.2.2.2 K F D u w871936 w δ q h2 hap hfr w800715 hnn
  have hnA : n746359 w u = max (w (u a)) (w (u b)) := by
    rw [w217165.w842862, ← w217165.w027096 w u,
      ← w217165.w221712 w u, ha, hb]
  have w890153 : v081207 w u = min (w (u a)) (w (u b)) / max (w (u a)) (w (u b)) := by
    unfold v081207
    rw [hnA, ← w217165.w027096 w u, ← w217165.w221712 w u,
      ha, hb]
  obtain ⟨k, l, w794563, w039883, w750617⟩ : ∃ k l, ((k = a ∧ l = b) ∨ (k = b ∧ l = a)) ∧
      v081207 w u = w (u k / u l) ∧ n746359 w u = w (u l) := by
    rcases le_total (w (u a)) (w (u b)) with h | h
    · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, by rw [w890153, min_eq_left h, max_eq_right h, map_div₀],
        by rw [hnA, max_eq_right h]⟩
    · exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, by rw [w890153, min_eq_right h, max_eq_left h, map_div₀],
        by rw [hnA, max_eq_left h]⟩
  have w213830 : ∀ i, v (u i) ≤ v (u l) := by
    intro i
    have hw : w (u i / u l) ≤ 1 := by
      rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 (w713276 l)), ← w750617]
      exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    have hv1 := (hT _ (w026853 i l)).2 hw
    rwa [map_div₀, div_le_one₀ ((Valuation.pos_iff v).2 (w713276 l))] at hv1
  have w590860 : n746359 v u = v (u l) :=
    le_antisymm (Finset.sup_le fun i _ => w213830 i) (Finset.le_sup (f := fun i => v (u i))
      (Finset.mem_univ l))
  have w423227 : w875373 (v081207 w u) = w875373 (v (u k)) - w875373 (v (u l)) := by
    rw [w039883, (hT _ (w026853 k l)).1, map_div₀, w319878 (w127435 (w713276 k)) (w127435 (w713276 l))]
  have w472461 : w875373 (v081207 w u) = 0 ∨ 7 ≤ w875373 (v081207 w u) := by
    have h := w552858 v w573381 (by obtain ⟨t, ht⟩ := ht; exact ⟨t, by rw [ht]⟩) k
    rw [w423227, ← w590860]
    exact h
  have w416294 : u a / u b ≠ 0 := div_ne_zero (w713276 a) (w713276 b)
  have w424390 : v407895 D (u a / u b) ≠ 0 := fun h => w941567 (by rw [h, map_zero])
  have w641463 : D (u a / u b) ≠ 0 := fun h => w424390 (by simp [v407895, h])
  have w606466 : v407895 D (u a / u b) ∈ w606219 D δ q u :=
    hQ (w565538 (List.mem_append_left _ (w175319 D δ u a b)) w424390)
      (by norm_num)
  have w863943 : w875373 (w (v407895 D (u a / u b))) = w875373 (v (D (u a / u b))) - w875373 (v (u a / u b)) := by
    rw [(hT _ w606466).1, show v407895 D (u a / u b) = D (u a / u b) / (u a / u b) from rfl, map_div₀,
      w319878 (w127435 w641463) (w127435 w416294)]
  have hvU : w875373 (v (u a / u b)) = w875373 (v (u a)) - w875373 (v (u b)) := by
    rw [map_div₀, w319878 (w127435 (w713276 a)) (w127435 (w713276 b))]
  have w863007 : v081207 w u ≠ 0 := by rw [w039883]; exact w136275 (div_ne_zero (w713276 k) (w713276 l))
  have w924993 : w (v407895 D (u a / u b)) ≠ 0 := w941567
  set P := v081207 w u * (v081207 w u * w (v407895 D (u a / u b)) ^ 7) with hP
  have w052568 : v081207 w u * w439130.w559789.f670928 D w u = P := by rw [hep]
  have hP0 : P ≠ 0 := mul_ne_zero w863007 (mul_ne_zero w863007 (pow_ne_zero _ w924993))
  have w396272 : w875373 P = 2 * w875373 (v081207 w u) + 7 * w875373 (w (v407895 D (u a / u b))) := by
    rw [hP, w028924 w863007 (mul_ne_zero w863007 (pow_ne_zero _ w924993)),
      w028924 w863007 (pow_ne_zero _ w924993), w311758 w924993]
    push_cast
    ring
  have w036682 : w875373 P ≤ 0 := by
    by_cases hN : w623087 D w u
    · obtain ⟨hR, hjs, -, -⟩ := w664087.2.2 hN
      rw [w052568] at hR hjs
      have w901503 : w439130.w559789.w541482 D w δ u =
          w ((∏ i, u i) * w793085 D δ u ^ 7 * u l ^ 3) := by
        unfold w439130.w559789.w541482
        rw [if_pos hN, w750617, map_mul w _ (u l ^ 3), map_pow w (u l)]
      rw [w901503] at hR hjs
      have w595136 : w ((∏ i, u i) * w793085 D δ u ^ 7 * u l ^ 3) ≠ 0 := by
        intro h0
        apply w835017
        rw [hR, h0]
        simp
      have w632629 : w793085 D δ u ≠ 0 := by
        intro h0
        apply w595136
        simp [h0]
      have w684781 : w414941 14 (w439130.w559789.w083519 D δ u ++
          (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => v139093 D δ q (u ∘ σ))
          ((∏ i, u i) * w793085 D δ u ^ 7 * u l ^ 3) := by
        rw [Fin.prod_univ_four]
        exact w220975 (w220975 (w220975 (w220975
          (w220975 (w395157 0) (w395157 1)) (w395157 2)) (w395157 3))
          (w976821 (w565538 (List.mem_append_left _ (w262048 D δ u))
            w632629) 7)) (w976821 (w395157 l) 3)
      have w974970 : w414941 11 (w439130.w559789.w083519 D δ u ++
          (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => v139093 D δ q (u ∘ σ))
          (u k / u l * (u k / u l * v407895 D (u a / u b) ^ 7)) :=
        w220975 (w749102 (w395157 k) (w395157 l)) (w220975
          (w749102 (w395157 k) (w395157 l)) (w976821 (w565538
            (List.mem_append_left _ (w175319 D δ u a b)) w424390) 7))
      have hwP : w (u k / u l * (u k / u l * v407895 D (u a / u b) ^ 7)) = P := by
        rw [hP, map_mul, map_mul, map_pow, ← w039883]
      have gg := hQ (w749102 w684781 w974970) (by norm_num)
      have hlt : w ((∏ i, u i) * w793085 D δ u ^ 7 * u l ^ 3 /
          (u k / u l * (u k / u l * v407895 D (u a / u b) ^ 7))) ≤ 1 := by
        rw [map_div₀, hwP]
        exact ((div_lt_one₀ (zero_lt_iff.2 hP0)).2 hjs).le
      have w112245 := w461629 (w573381.1 _) ((hT _ gg).2 hlt)
      rw [← (hT _ gg).1, map_div₀, hwP, w319878 w595136 hP0] at w112245
      have w981542 : w875373 (w439130.w559789.w492462 D w δ u) =
          6 * w875373 P + 8 * w875373 (w ((∏ i, u i) * w793085 D δ u ^ 7 * u l ^ 3)) := by
        rw [hR, w028924 (pow_ne_zero _ hP0) (pow_ne_zero _ w595136),
          w311758 hP0, w311758 w595136]
        push_cast
        ring
      omega
    · obtain ⟨-, hR⟩ := w664087.2.1 hN
      rw [w052568] at hR
      rw [hR, w311758 hP0] at w947021
      omega
  have w265388 := (hD _ w641463).2
  have w880511 : w875373 (v081207 w u) = 0 := by omega
  have hab : w875373 (v (u a)) = w875373 (v (u b)) := by
    rcases w794563 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hD0 := (hD _ w641463).1 (by omega)
  omega

theorem w619963 : w176095 → w200138 → w608355 fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, w439130.w559789.o153732 D (C.S y).w579066 u < w439130.w559789.f670928 D (C.S y).w579066 u ∧
      ∀ d, w439130.w559789.o153732 D ((C.S y).w d) u < w439130.w559789.f670928 D ((C.S y).w d) u) →
    ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ w875373 ((C.S y).w d (lam D (w859662 (C.S y).w579066 u))) := by
  intro hG hQ K F _ _ _ _ _ D u w871936 w552858 B hB C hz y d hd
  rcases C.kinds y d with he | hf | ⟨v, w573381, ht, hD, -, hT⟩
  · exact absurd he hd
  · exact w467638 hB (C.S y) (C.q y d) d hf (C.S y).w579066
  · rw [(w777117 hG hQ K F D u w871936 w552858 B hB C hz).1 y d]
    have w947021 : w875373 (w439130.w559789.w492462 D ((C.S y).w d) ((C.S y).δ d) u) = 0 :=
      ((hQ K F D u w871936 w552858 B hB C).1.2 y).1 d
    have w387345 : (C.S y).w d 2 < 1 := by
      rw [w217165.w793764]
      exact w217165.w139478 (C.S y)
    exact w636549 hG w871936 w552858 w387345 ((C.S y).ap d) (C.frob y d)
      (w217165.w819069 hG hQ K F D u w871936 w552858 B hB C y d).1 ((hz y).2 d) w947021
      v w573381 ht hD hT

theorem w513993 {α : Type} (f : α → ℤ) (hfin : {d | f d ≠ 0}.Finite)
    (h0 : ∀ d, 0 ≤ f d) (hs : ∑ᶠ d, f d = 0) (d : α) : f d = 0 := by
  have := single_le_finsum d (f := f) hfin h0
  have := h0 d
  omega

theorem w650780 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : w280684 D B T)
    (g : C.V → F)
    (w107963 : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y'))
    (y : C.V) (d : (C.S y).Dir) (y' : C.V) (d' : (C.S y').Dir) (he : C.Edge ⟨y, d⟩ ⟨y', d'⟩) :
    ∃ len : ℝ, 0 < len ∧ w553964 ((C.S y').w579066 (g y')) =
      w553964 ((C.S y).w579066 (g y)) - len * (w875373 ((C.S y).w d (g y)) : ℝ) := by
  obtain ⟨h, hT, h1, h2⟩ := w107963 y d y' d' he
  obtain ⟨-, -, len, hlen, hl⟩ := C.edge _ _ he
  have w667311 := (hl h hT).2.1
  simp only at w667311
  rw [h1, h2, (C.S y').size, (C.S y).size] at w667311
  exact ⟨len, hlen, w667311⟩

theorem w100816 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : w280684 D B T)
    (g : C.V → F)
    (w890221 : ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ w875373 ((C.S y).w d (g y)))
    (w107963 : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y'))
    (y : C.V) (hy : ∀ z, w553964 ((C.S z).w579066 (g z)) ≤ w553964 ((C.S y).w579066 (g y))) (d : (C.S y).Dir) :
    0 ≤ w875373 ((C.S y).w d (g y)) := by
  by_cases he : ∃ e', C.Edge ⟨y, d⟩ e'
  · obtain ⟨⟨y', d'⟩, he⟩ := he
    obtain ⟨len, hlen, hl⟩ := w650780 C g w107963 y d y' d' he
    have hz := hy y'
    have hpos : (0 : ℝ) ≤ len * (w875373 ((C.S y).w d (g y)) : ℝ) := by linarith
    have : (0 : ℝ) ≤ (w875373 ((C.S y).w d (g y)) : ℝ) := (mul_nonneg_iff_of_pos_left hlen).mp hpos
    exact_mod_cast this
  · exact w890221 y d he

theorem w239847 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : w280684 D B T)
    (g : C.V → F)
    (w890221 : ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ w875373 ((C.S y).w d (g y)))
    (w107963 : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y'))
    (y : C.V) (hy : ∀ z, w553964 ((C.S z).w579066 (g z)) ≤ w553964 ((C.S y).w579066 (g y))) :
    (∀ d, w875373 ((C.S y).w d (g y)) = 0) ∧ ∀ d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ →
      w553964 ((C.S y').w579066 (g y')) = w553964 ((C.S y).w579066 (g y)) := by
  have h0 : ∀ d, w875373 ((C.S y).w d (g y)) = 0 := fun d =>
    w513993 (fun d => w875373 ((C.S y).w d (g y))) ((C.S y).fin (g y))
      (w100816 C g w890221 w107963 y hy) ((C.S y).sum (g y)) d
  refine ⟨h0, fun d y' d' he => ?_⟩
  obtain ⟨len, -, hl⟩ := w650780 C g w107963 y d y' d' he
  rw [hl, h0 d]
  simp

theorem w603218 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → (F → F) → Set F} (C : w280684 D B T) (g : C.V → F)
    (hg : ∀ y, g y ≠ 0)
    (w890221 : ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ w875373 ((C.S y).w d (g y)))
    (w107963 : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y')) :
    ∀ y, w553964 ((C.S y).w579066 (g y)) = w553964 ((C.S C.root).w579066 (g C.root)) ∧
      ∀ d, w875373 ((C.S y).w d (g y)) = 0 := by
  haveI : Nonempty C.V := ⟨C.root⟩
  haveI := C.finite
  obtain ⟨w258636, w895458⟩ := Finite.exists_max (fun z => w553964 ((C.S z).w579066 (g z)))
  have w424931 : ∀ a b, (∃ d d', C.Edge ⟨a, d⟩ ⟨b, d'⟩) →
      (w553964 ((C.S a).w579066 (g a)) = w553964 ((C.S w258636).w579066 (g w258636)) ↔
        w553964 ((C.S b).w579066 (g b)) = w553964 ((C.S w258636).w579066 (g w258636))) := by
    rintro a b ⟨d, d', he⟩
    constructor
    · intro ha
      have hmax : ∀ z, w553964 ((C.S z).w579066 (g z)) ≤ w553964 ((C.S a).w579066 (g a)) := fun z => ha ▸ w895458 z
      rw [(w239847 C g w890221 w107963 a hmax).2 d b d' he, ha]
    · intro hb
      have hmax : ∀ z, w553964 ((C.S z).w579066 (g z)) ≤ w553964 ((C.S b).w579066 (g b)) := fun z => hb ▸ w895458 z
      rw [(w239847 C g w890221 w107963 b hmax).2 d' a d (C.symm _ _ he), hb]
  have w432456 : ∀ x, (w553964 ((C.S C.root).w579066 (g C.root)) = w553964 ((C.S w258636).w579066 (g w258636)) ↔
      w553964 ((C.S x).w579066 (g x)) = w553964 ((C.S w258636).w579066 (g w258636))) := by
    intro x
    induction C.conn x with
    | refl => exact Iff.rfl
    | tail _ hbc ih => exact ih.trans (w424931 _ _ hbc)
  have hr := (w432456 w258636).mpr rfl
  intro y
  have hy := (w432456 y).mp hr
  refine ⟨hy.trans hr.symm, ?_⟩
  have hmax : ∀ z, w553964 ((C.S z).w579066 (g z)) ≤ w553964 ((C.S y).w579066 (g y)) := fun z => hy ▸ w895458 z
  exact (w239847 C g w890221 w107963 y hmax).1

theorem w347360 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    w553964 (a * b) = w553964 a + w553964 b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp [w553964]
  rfl

theorem w292240 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    w875373 (a * b) = w875373 a + w875373 b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  unfold w875373
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero,
    ← neg_add]
  rfl

theorem w038531 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w553964 (a ^ n) = n * w553964 a := by
  induction n with
  | zero => simp [w553964]; rfl
  | succ n ih =>
    rw [pow_succ, w347360 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem w303432 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w875373 (a ^ n) = n * w875373 a := by
  induction n with
  | zero => simp [w875373]; rfl
  | succ n ih =>
    rw [pow_succ, w292240 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem w023325 {X L : Γ} (hX : X ≠ 0) (hL : L ≠ 0) (w966046 : w875373 X = 0)
    (w262360 : w875373 L = 0) : ∃ Θ : Γ, Θ ≠ 0 ∧ w875373 Θ = 0 ∧ X = Θ ^ 28 * L ^ 98 ∧
      ∀ M : Γ, M ≠ 0 → w875373 M = 0 → X ≤ M ^ 28 * L ^ 98 → Θ ≤ M := by
  set Θ : Γ := ((Multiplicative.ofAdd (toLex (((w553964 X - 98 * w553964 L) / 28 : ℝ), (0 : ℤ))) :
    Multiplicative (ℝ ×ₗ ℤ)) : Γ) with w064149
  have hΘ : Θ ≠ 0 := WithZero.coe_ne_zero
  have w260820 : w553964 Θ = (w553964 X - 98 * w553964 L) / 28 := by simp [w064149, w553964]
  have w248932 : w875373 Θ = 0 := by simp [w064149, w875373]
  have hP : ∀ M : Γ, M ≠ 0 → M ^ 28 * L ^ 98 ≠ 0 := fun M hM =>
    mul_ne_zero (pow_ne_zero _ hM) (pow_ne_zero _ hL)
  have hPl : ∀ M : Γ, M ≠ 0 → w553964 (M ^ 28 * L ^ 98) = 28 * w553964 M + 98 * w553964 L := fun M hM => by
    rw [w347360 (pow_ne_zero _ hM) (pow_ne_zero _ hL), w038531 hM,
      w038531 hL]
    push_cast
    ring
  refine ⟨Θ, hΘ, w248932, ?_, fun M hM w646646 w540962 => ?_⟩
  · refine w461213 _ _ hX (hP Θ hΘ) ?_ ?_
    · rw [hPl Θ hΘ, w260820]; ring
    · rw [w292240 (pow_ne_zero _ hΘ) (pow_ne_zero _ hL), w303432 hΘ,
        w303432 hL, w248932, w262360, w966046]
      simp
  · apply w975660.w901823 hΘ hM w248932 w646646
    have h := w975660.w591046 hX w540962
    rw [hPl M hM] at h
    rw [w260820]
    linarith

theorem w787389 : w176095 → w200138 → w608355 fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, v081207 ((C.S x).w d) u ≤ (C.S x).w d 2) →
    (∀ y, w439130.w559789.o153732 D (C.S y).w579066 u < w439130.w559789.f670928 D (C.S y).w579066 u ∧
      ∀ d, w439130.w559789.o153732 D ((C.S y).w d) u < w439130.w559789.f670928 D ((C.S y).w d) u) →
    ∀ L, L ≠ 0 → w875373 L = 0 → (∀ y, (C.S y).w579066 (lam D (w859662 (C.S y).w579066 u)) = L ∧
      ∀ d, (C.S y).w d (lam D (w859662 ((C.S y).w d) u)) = L) →
    ∃ Θ, Θ ≠ 0 ∧ w875373 Θ = 0 ∧ Θ ≤ (C.S C.root).w579066 2 ∧
      ∀ y, w439130.w559789.w492462 D (C.S y).w579066 (C.S y).δ0 u = Θ ^ 28 * L ^ 98 := by
  intro hG hQ K F _ _ _ _ _ D u w871936 w552858 B hB C hx hz L hL w270582 w980278
  obtain ⟨x, d, hxd⟩ := hx
  have hQ' := hQ K F D u w871936 w552858 B hB C
  obtain ⟨X, w221785⟩ := hQ'.1.1
  have hBA := w217165.w076096 hG hQ K F D u w871936 w552858 B hB C x d
  have hX : X ≠ 0 := by rw [← w221785 x]; exact hBA.2
  have w966046 : w875373 X = 0 := by
    have hodd : w875373 (w439130.w559789.w492462 D ((C.S x).w d) ((C.S x).δ d) u) = 0 := hQ'.1.2 x |>.1 d
    rw [← w221785 x, ← hBA.1]; exact hodd
  obtain ⟨Θ, hΘ, w248932, w433214, w159613⟩ := w023325 hX hL w966046 w270582
  have htwo := w217165.w793764 (C.S x) d
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have w387345 : (C.S x).w d 2 < 1 := by
    rw [htwo]; simpa using (C.S x).small
  have hBC := (w217165.w819069 hG hQ K F D u w871936 w552858 B hB C x d).1
  have hH := (w693916 hG K F D u w871936 ((C.S x).w d) ((C.S x).δ d) (C.q x d) w387345
    ((C.S x).ap d) (C.frob x d) hBC ((hz x).2 d)).2.2.2
  rw [(w980278 x).2 d, hBA.1, w221785 x] at hH
  have hle : X ≤ ((C.S C.root).w579066 2) ^ 28 * L ^ 98 := by
    refine hH.trans (mul_le_mul_left (pow_le_pow_left' ?_ 28) _)
    rw [w081507 u C C.root x, ← htwo]
    exact hxd
  refine ⟨Θ, hΘ, w248932, w159613 _ ((Valuation.ne_zero_iff _).mpr h2) ((C.S C.root).w342915 2) hle,
    fun y => ?_⟩
  rw [w221785 y, w433214]

theorem w073010 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [w859662 w u, w023256 (w859662 w u)], v081207 w b = v081207 w u := by
  have hl := w217165.w071580 w u
  have hs : v081207 w (w859662 w u) = v081207 w u := by
    unfold v081207
    rw [w217165.w597107, max_eq_right hl.1, max_eq_right hl.2,
      w217165.w027096, w217165.w221712]
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact hs
  · rw [← hs]
    unfold v081207
    rw [w217165.w772227]
    show min (max (w (w859662 w u 2)) (w (w859662 w u 3))) (max (w (w859662 w u 0)) (w (w859662 w u 1))) /
      n746359 w (w859662 w u) = _
    rw [min_comm]

theorem w513571 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hsum : ∑ i, b i = 0) (w254759 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (h3 : w (b 3) = n746359 w b) (hs : w (b 0 + b 1) < n746359 w b) (hnn : w439130.w559789.o153732 D w b < w439130.w559789.f670928 D w b)
    (hep : w439130.w559789.f670928 D w b = w (b 1 / b 3 * lam D b ^ 7))
    (w857782 : ¬ w623087 D w b → w439130.w559789.w492462 D w δ b = (v081207 w b * w439130.w559789.f670928 D w b) ^ 14)
    (w944431 : w623087 D w b → w439130.w559789.w492462 D w δ b = (v081207 w b * w439130.w559789.f670928 D w b) ^ 6 * w439130.w559789.w541482 D w δ b ^ 8) :
    if w (b 0 + b 1) < w (b 1) then
      w439130.w559789.w492462 D w δ b * w (b 1 / b 3) ^ 28 = w (b 1 * w793085 D δ b / lam D b) ^ 56 * w (lam D b) ^ 98
    else w439130.w559789.w492462 D w δ b = w (b 1 / b 3) ^ 28 * w (lam D b) ^ 98 := by
  have w890153 := w217165.w225327 w w254759 h23 h3
  have w993545 : w623087 D w b ↔ w (b 0 + b 1) < w (b 1) :=
    ⟨fun h => h.2.1, fun h => ⟨hnn, h, h3 ▸ hs⟩⟩
  split_ifs with hc
  · rw [w944431 (w993545.2 hc), w890153, hep]
    have w704676 : w (b 0) = w (b 1) := by
      refine le_antisymm w254759 (not_lt.1 fun h => ?_)
      rw [Valuation.map_add_eq_of_lt_right w h] at hc
      exact lt_irrefl _ hc
    have w417024 := w217165.w215665 w hsum h23 h3 hs
    have hjs : w439130.w559789.w541482 D w δ b = w (b 1 * b 1 * b 3 * b 3 * w793085 D δ b ^ 7 * b 3 ^ 3) := by
      unfold w439130.w559789.w541482
      rw [if_pos (w993545.2 hc), Fin.prod_univ_four, ← h3]
      simp only [Valuation.map_mul, Valuation.map_pow, w704676, w417024]
    rw [hjs]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    field_simp [hb 3]
  · have hn : ¬ w623087 D w b := fun h => hc (w993545.1 h)
    rw [w857782 hn, w890153, hep]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    ring


theorem w428502 : w176095 → w775528 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), w276563 D w δ q u L Θ → w (u 0 + u 1) < n746359 w u ∧
    ∀ b ∈ [w859662 w u, w023256 (w859662 w u)], w (b 3) = n746359 w b → Θ ≤ w (b 1 / b 3) ∧
      if w (b 0 + b 1) < w (b 1) then w (b 1 * w793085 D δ b / lam D b) ^ 2 = Θ * w (b 1 / b 3)
      else w (b 1 / b 3) = Θ := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h
  obtain ⟨h2, hap, w613992, w800715, -, hnn, w635146, hL, -, w181890, hΘ, -, w155282⟩ := id h
  have w713276 := hu.ne
  have T := hG.1.2.2.2.2.2 K F D u hu w δ q h2 hap w613992 w800715 hnn
  have hH := w693916 hG K F D u hu w δ q h2 hap w613992 w800715 hnn
  have hsy := (hG.1.2.1 K F D u hu w δ q h2 hap w613992).2.1
  have hle := w217165.w726496 w u
  have hnA : n746359 w u ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (w713276 0))) (hle 0))
  have hs : w (u 0 + u 1) < n746359 w u := by
    by_cases hN : w623087 D w u
    · exact lt_of_lt_of_le hN.2.1 (hle 1)
    · have w890153 := (T.2.1 hN).1
      unfold v081207 at w890153
      rw [div_lt_iff₀ (zero_lt_iff.2 hnA), one_mul] at w890153
      rcases min_lt_iff.1 w890153 with w254759 | h23
      · exact lt_of_le_of_lt (w.map_add _ _) w254759
      · have e : u 0 + u 1 = -(u 2 + u 3) := by
          have := hu.eq
          rw [Fin.sum_univ_four] at this
          linear_combination this
        rw [e, Valuation.map_neg]
        exact lt_of_le_of_lt (w.map_add _ _) h23
  have w599386 : Θ ≤ v081207 w u := by
    have w243946 : L ^ 98 ≠ 0 := pow_ne_zero 98 hL
    have hR := hH.2.2.2
    rw [w181890, w635146] at hR
    have w809874 : Θ ^ 28 ≤ v081207 w u ^ 28 := by
      by_contra hlt
      push_neg at hlt
      exact absurd hR (not_le.2 (mul_lt_mul_of_pos_right hlt (zero_lt_iff.2 w243946)))
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 w809874
  have hl := w217165.w071580 w u
  have w472461 : ∀ b ∈ [w859662 w u, w023256 (w859662 w u)], w (b 0) ≤ w (b 1) ∧ w (b 2) ≤ w (b 3) := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hl
    · exact ⟨hl.2, hl.1⟩
  have w487369 : ∀ b ∈ [w859662 w u, w023256 (w859662 w u)], w (b 3) = n746359 w b → w (b 1 / b 3) = v081207 w u :=
    fun b hb h3 => by
      rw [← w217165.w225327 w (w472461 b hb).1 (w472461 b hb).2 h3,
        w073010 w u b hb]
  have w514489 : ∀ b ∈ [w859662 w u, w023256 (w859662 w u)], w (lam D b) = L := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact w635146
    · exact (w217165.w842586 D w _).trans w635146
  have w262360 : w (lam D (w859662 w u)) ≠ 0 := w635146 ▸ hL
  refine ⟨hs, fun b w367314 h3 => ?_⟩
  have hc1 : Θ ≤ w (b 1 / b 3) := (w487369 b w367314 h3).symm ▸ w599386
  refine ⟨hc1, ?_⟩
  have w555233 := w487369 b w367314 h3
  have hlb := w514489 b w367314
  have w935570 := w472461 b w367314
  have w657564 : b = w859662 w u ∨ b = w023256 (w859662 w u) := by simpa using w367314
  obtain ⟨σ, w985405, w718680, w995022⟩ : ∃ σ : Perm (Fin 4), b = u ∘ σ ∧
      w (b 0 + b 1) < n746359 w u ∧ w439130.w559789.o153732 D w b = w439130.w559789.o153732 D w u := by
    rcases w657564 with h | h <;> rw [h]
    · exact ⟨_, w217165.w372266 w u,
        by rw [w217165.w549474]; exact hs,
        w217165.w626444 D w w713276⟩
    · have hss : w439130.w559789.w897359 D (w859662 w u) := by
        rw [w217165.w372266]; exact w217165.w568921 hu _
      have e : w023256 (w859662 w u) 0 + w023256 (w859662 w u) 1 = -(w859662 w u 0 + w859662 w u 1) := by
        have := hss.eq
        rw [Fin.sum_univ_four] at this
        show w859662 w u 2 + w859662 w u 3 = _
        linear_combination this
      obtain ⟨π, hπ⟩ : ∃ π : Perm (Fin 4), w859662 w u = u ∘ π :=
        ⟨_, w217165.w372266 w u⟩
      refine ⟨π * (swap 0 2 * swap 1 3), by rw [w217165.w960589, hπ]; rfl,
        ?_, ?_⟩
      · rw [e, Valuation.map_neg, w217165.w549474]; exact hs
      · rw [w217165.w034172, w217165.w626444 D w w713276]
  subst w985405
  have hbs : w439130.w559789.w897359 D (u ∘ σ) := w217165.w568921 hu σ
  have w899916 : w135607 D w δ q (u ∘ σ) := w217165.w603939 hsy w800715 σ
  have hnn' : w439130.w559789.o153732 D w (u ∘ σ) < w439130.w559789.f670928 D w (u ∘ σ) := by
    rw [w995022, w217165.w993674]; exact hnn
  have T' := hG.1.2.2.2.2.2 K F D (u ∘ σ) hbs w δ q h2 hap w613992 w899916 hnn'
  have hep : w439130.w559789.f670928 D w (u ∘ σ) = w ((u ∘ σ) 1 / (u ∘ σ) 3 * lam D (u ∘ σ) ^ 7) := by
    rw [w217165.w993674, hH.2.2.1, Valuation.map_mul, Valuation.map_pow, hlb,
      w555233, w635146]
  have hr := w513571 D w δ hbs.ne hbs.eq w935570.1 w935570.2 h3
    (by rw [w217165.w910204]; exact w718680) hnn' hep (fun h => (T'.2.1 h).2)
    (fun h => (T'.2.2 h).1)
  rw [hsy σ, w181890, hlb] at hr
  have hX : w ((u ∘ σ) 1 / (u ∘ σ) 3) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hΘ) hc1)
  have w445175 : L ^ 98 ≠ 0 := pow_ne_zero 98 hL
  have w809874 : (28 : ℕ) ≠ 0 := by norm_num
  by_cases hc : w ((u ∘ σ) 0 + (u ∘ σ) 1) < w ((u ∘ σ) 1)
  · rw [if_pos hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' w809874).1 ?_
    apply mul_right_cancel₀ w445175
    rw [← pow_mul, mul_pow, ← hr]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  · rw [if_neg hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' w809874).1 ?_
    apply mul_right_cancel₀ w445175
    rw [← hr]

theorem w160707 {F : Type} [Field F] (w : Valuation F Γ) {X E A1 A2 w800264 w029086 w771673 : F}
    {M : Γ} (h : X = E - A1 - A2 - w800264 - w029086 - w771673) (hE : w E ≤ M) (h1 : w A1 ≤ M)
    (h2 : w A2 ≤ M) (h3 : w w800264 ≤ M) (h4 : w w029086 ≤ M) (h5 : w w771673 ≤ M) : w X ≤ M := by
  rw [h]
  exact w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_sub_le hE h1) h2) h3) h4) h5

theorem w724349 {a x y : Γ} (h : a ≤ max x y) : a ^ 2 ≤ max (x ^ 2) (y ^ 2) := by
  rcases le_max_iff.1 h with h | h
  · exact le_max_of_le_left (pow_le_pow_left₀ zero_le h 2)
  · exact le_max_of_le_right (pow_le_pow_left₀ zero_le h 2)

theorem w866481 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (s : Fin 4 → F) {a0 a1 a3 : F} (e0 : s 0 = a0) (e1 : s 1 = a1) (w694113 : s 3 = a3)
    (hU : -a1 / a3 ≠ 0) (hB : (a0 + a1) / a3 ≠ 0) (h1B : 1 + (a0 + a1) / a3 ≠ 0) :
    w057948 D δ q s * (1 + (a0 + a1) / a3) ^ 2 =
      ((a0 + a1) / a3 * w403562 D δ (-a1 / a3) ((a0 + a1) / a3)) ^ 2 +
      q (-a1 / a3) / (-a1 / a3) ^ 2 * ((a0 + a1) / a3 * v407895 D ((a0 + a1) / a3)) ^ 2 +
      q ((a0 + a1) / a3) * v407895 D (-a1 / a3) ^ 2 +
      (a0 + a1) / a3 * v407895 D (-a1 / a3) * ((a0 + a1) / a3 * v407895 D ((a0 + a1) / a3)) +
      v407895 D (-a1 / a3) * ((a0 + a1) / a3 * v407895 D ((a0 + a1) / a3)) -
      (a0 + a1) / a3 * v407895 D (-a1 / a3) ^ 2 := by
  subst e0 e1 w694113
  show (_ / _) * _ = _
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 h1B)]
  generalize (s 0 + s 1) / s 3 = B at hB ⊢
  generalize -s 1 / s 3 = U at hU ⊢
  unfold v489398
  field_simp
  ring

theorem w187797 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (y : F) : v407895 D (-y) = v407895 D y := by
  unfold v407895; rw [map_neg, neg_div_neg_eq]

theorem w554125 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g k : F) : w403562 D δ g k = -w403562 D δ k g := by
  unfold w403562; rw [w217165.w938710 D δ g k]; ring

theorem w925646 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : v090508 2 w δ) (w503105 : w 2 ≠ 0)
    {g1 g2 k : F} (h1 : g1 ≠ 0) (h2 : g2 ≠ 0) (hk : k ≠ 0) :
    w (w403562 D δ (g1 * g2) k - w403562 D δ g1 k - w403562 D δ g2 k) ≤ w (v407895 D k) := by
  have e : w403562 D δ (g1 * g2) k - w403562 D δ g1 k - w403562 D δ g2 k =
      (symbol D δ (g1 * g2) k - symbol D δ g1 k - symbol D δ g2 k) / 2 := by unfold w403562; ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 w503105)]
  calc _ ≤ w 2 * w (v407895 D k) := w217165.w164805 D h h1 h2 hk
    _ = w (v407895 D k) * w 2 := mul_comm _ _

theorem w370355 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : v090508 2 w δ) (w503105 : w 2 ≠ 0)
    {g1 g2 k : F} (h1 : g1 ≠ 0) (h2 : g2 ≠ 0) (hk : k ≠ 0) :
    w (w403562 D δ k (g1 * g2) - w403562 D δ k g1 - w403562 D δ k g2) ≤ w (v407895 D k) := by
  rw [w554125 D δ k (g1 * g2), w554125 D δ k g1,
    w554125 D δ k g2]
  have e : -w403562 D δ (g1 * g2) k - -w403562 D δ g1 k - -w403562 D δ g2 k =
      -(w403562 D δ (g1 * g2) k - w403562 D δ g1 k - w403562 D δ g2 k) := by ring
  rw [e, Valuation.map_neg]
  exact w925646 D h w503105 h1 h2 hk

theorem w299381 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : v090508 2 w δ) (w503105 : w 2 ≠ 0)
    (k : F) : w (w403562 D δ 1 k) ≤ w (v407895 D k) := by
  unfold w403562
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 w503105)]
  calc _ ≤ w 2 * w (v407895 D k) := w217165.w966095 D h k
    _ = w (v407895 D k) * w 2 := mul_comm _ _

theorem w741786 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : v090508 2 w δ) (w503105 : w 2 ≠ 0)
    {k : F} (hk : k ≠ 0) : w (w403562 D δ (-1) k) ≤ w (v407895 D k) := by
  have w739633 : (2 : F) ≠ 0 := fun h0 => w503105 (by rw [h0, map_zero])
  have a := h.add 1 (-1)
  simp only [add_neg_cancel, map_one, Valuation.map_neg, max_self, mul_one, Nat.cast_ofNat] at a
  rw [w217165.w915121 h] at a
  have wd : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rw [Valuation.map_neg]; exact a) (w217165.w235976 h)
  have e : w403562 D δ (-1) k = -δ (-1) * v407895 D k / 2 := by
    unfold w403562 symbol v407895
    rw [map_neg, Derivation.map_one_eq_zero]
    field_simp
    ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 w503105), map_mul, Valuation.map_neg]
  calc w (δ (-1)) * w (v407895 D k) ≤ w 2 * w (v407895 D k) := mul_le_mul' wd le_rfl
    _ = w (v407895 D k) * w 2 := mul_comm _ _

theorem w869902 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : v090508 2 w δ) (w503105 : w 2 ≠ 0)
    {y k : F} (hy : y ≠ 0) (hk : k ≠ 0) : w (w403562 D δ (-y) k - w403562 D δ y k) ≤ w (v407895 D k) := by
  have a := w925646 D h w503105 (neg_ne_zero.2 one_ne_zero) hy hk
  rw [neg_one_mul] at a
  have e : w403562 D δ (-y) k - w403562 D δ y k =
      (w403562 D δ (-y) k - w403562 D δ (-1) k - w403562 D δ y k) + w403562 D δ (-1) k := by ring
  rw [e]
  exact w.map_add_le a (w741786 D h w503105 hk)

theorem w867593 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : v090508 2 w δ) (w503105 : w 2 ≠ 0)
    {x k : F} (hx : x ≠ 0) (hk : k ≠ 0) :
    w (w403562 D δ x k + w403562 D δ (1 / x) k) ≤ w (v407895 D k) := by
  have a := w925646 D h w503105 hx (one_div_ne_zero hx) hk
  rw [mul_one_div_cancel hx] at a
  have e : w403562 D δ x k + w403562 D δ (1 / x) k =
      w403562 D δ 1 k - (w403562 D δ 1 k - w403562 D δ x k - w403562 D δ (1 / x) k) := by ring
  rw [e]
  exact w.map_sub_le (w299381 D h w503105 k) a

theorem w733161 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hs0 : b 0 + b 1 ≠ 0) :
    (b 0 + b 1) / b 3 * v407895 D ((b 0 + b 1) / b 3) - (b 0 + b 1) / b 3 * v407895 D (-b 1 / b 3) =
      b 1 / b 3 * (b 0 / b 1 * v407895 D (b 0 / b 1)) := by
  have h0 := hb 0; have h1 := hb 1; have h3 := hb 3
  rw [neg_div, w187797, w217165.w521431 D hs0 h3,
    w217165.w521431 D h1 h3, w217165.w521431 D h0 h1]
  unfold v407895
  rw [map_add]
  field_simp
  ring

theorem w408215 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hs0 : b 0 + b 1 ≠ 0)
    (hsum : b 0 + b 1 + b 2 + b 3 = 0) :
    (b 2 + b 3) / b 1 * v407895 D ((b 2 + b 3) / b 1) = -(b 0 / b 1 * v407895 D (b 0 / b 1)) := by
  have h0 := hb 0; have h1 := hb 1
  have e : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  rw [e, neg_div, w187797, w217165.w521431 D hs0 h1,
    w217165.w521431 D h0 h1]
  unfold v407895
  rw [map_add]
  field_simp
  ring

theorem w386863 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (w628094 : v090508 2 w δ) (w503105 : w 2 ≠ 0) {b : Fin 4 → F}
    (hb : ∀ i, b i ≠ 0) (hs0 : b 0 + b 1 ≠ 0) (hsum : b 0 + b 1 + b 2 + b 3 = 0) :
    w ((b 2 + b 3) / b 1 * w403562 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) -
      b 1 * w793085 D δ b / (b 1 / b 3)) ≤
      max (w ((b 2 + b 3) / b 1 * v407895 D ((b 2 + b 3) / b 1)))
        (w ((b 2 + b 3) / b 1) * w (v407895 D (b 1 / b 3))) := by
  have h0 := hb 0; have h1 := hb 1; have h3 := hb 3
  have w498682 : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  have hx : b 1 / b 3 ≠ 0 := div_ne_zero h1 h3
  have w347809 : (b 2 + b 3) / b 1 ≠ 0 := by rw [w498682]; exact div_ne_zero (neg_ne_zero.2 hs0) h1
  have w094317 : -b 3 / b 1 = -(1 / (b 1 / b 3)) := by field_simp
  have eB : (b 0 + b 1) / b 3 = -(b 1 / b 3) * ((b 2 + b 3) / b 1) := by
    rw [w498682]; field_simp
  have w431667 : b 1 * w793085 D δ b / (b 1 / b 3) =
      -((b 2 + b 3) / b 1) * w403562 D δ (b 1 / b 3) ((b 0 + b 1) / b 3) := by
    unfold w793085; rw [w498682]; field_simp
  have w630743 := w869902 D w628094 w503105 (one_div_ne_zero hx) w347809
  have w367541 := w867593 D w628094 w503105 hx w347809
  have w384483 := w370355 D w628094 w503105 (neg_ne_zero.2 hx) w347809 hx
  have w424067 := w869902 D w628094 w503105 hx hx
  have w547274 : w403562 D δ (b 1 / b 3) (b 1 / b 3) = 0 := by
    unfold w403562; rw [w217165.w115506]; simp
  rw [w547274, sub_zero] at w424067
  have w891116 : w403562 D δ (b 1 / b 3) (-(b 1 / b 3)) = -w403562 D δ (-(b 1 / b 3)) (b 1 / b 3) :=
    w554125 D δ _ _
  set M := max (w (v407895 D ((b 2 + b 3) / b 1))) (w (v407895 D (b 1 / b 3))) with hM
  have hsum' : w (w403562 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) +
      w403562 D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) ≤ M := by
    rw [w094317, eB]
    have e : w403562 D δ (-(1 / (b 1 / b 3))) ((b 2 + b 3) / b 1) +
        w403562 D δ (b 1 / b 3) (-(b 1 / b 3) * ((b 2 + b 3) / b 1)) =
        (w403562 D δ (-(1 / (b 1 / b 3))) ((b 2 + b 3) / b 1) -
          w403562 D δ (1 / (b 1 / b 3)) ((b 2 + b 3) / b 1)) +
        (w403562 D δ (b 1 / b 3) ((b 2 + b 3) / b 1) + w403562 D δ (1 / (b 1 / b 3)) ((b 2 + b 3) / b 1)) +
        (w403562 D δ (b 1 / b 3) (-(b 1 / b 3) * ((b 2 + b 3) / b 1)) -
          w403562 D δ (b 1 / b 3) (-(b 1 / b 3)) - w403562 D δ (b 1 / b 3) ((b 2 + b 3) / b 1)) -
        w403562 D δ (-(b 1 / b 3)) (b 1 / b 3) := by
      rw [w891116]; ring
    rw [e]
    refine w.map_sub_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
    · exact w630743.trans (le_max_left _ _)
    · exact w367541.trans (le_max_left _ _)
    · exact w384483.trans (le_max_right _ _)
    · exact w424067.trans (le_max_right _ _)
  have e : (b 2 + b 3) / b 1 * w403562 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) -
      b 1 * w793085 D δ b / (b 1 / b 3) = (b 2 + b 3) / b 1 * (w403562 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) +
        w403562 D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) := by
    rw [w431667]; ring
  rw [e, map_mul]
  rcases le_max_iff.1 hsum' with h | h
  · refine le_max_of_le_left ?_
    rw [map_mul]; exact mul_le_mul' le_rfl h
  · exact le_max_of_le_right (mul_le_mul' le_rfl h)

theorem w127696 {L w934137 f mu Θ H0 H2 w847787 w153466 w806956 G w176945 : Γ} (hL : L ≠ 0) (w029106 : f ≠ 0)
    (hf1 : f < 1) (hT : w934137 < L) (w952903 : mu ≤ 1) (w365311 : mu ≠ 0)
    (hG : (mu * G) ^ 2 = Θ * mu * L ^ 2)
    (hJ2 : w153466 ≤ max (G ^ 2) (max (w934137 ^ 2) ((f * L) ^ 2)))
    (w932084 : f * L ^ 2 ≤ max H2 (max w153466 (max (w934137 ^ 2) (max (f ^ 2 * L ^ 2)
      (max (f * L * w934137) (L * w934137))))))
    (w866059 : w806956 ≤ max (mu * f * L) (mu * w934137)) (w632629 : w847787 ≤ max ((mu * G) ^ 2) (w806956 ^ 2))
    (w648101 : L * (mu * w934137) ≤ max H0 (max w847787 (max (w806956 ^ 2) (max ((mu * f) ^ 2 * L ^ 2)
      (mu * f * L * w806956)))))
    (w314287 : H0 ^ 7 ≤ w176945 * (L ^ 2) ^ 7 * mu ^ 4) (N2 : mu ^ 4 * H2 ^ 7 ≤ w176945 * (L ^ 2) ^ 7) :
    (mu * f) ^ 7 ≤ max w176945 (Θ ^ 7) := by
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL
  have w528550 : (L ^ 2) ^ 7 ≠ 0 := pow_ne_zero 7 hL2
  have hmf : mu * f ≤ f := mul_le_of_le_one_left' w952903
  have w518759 : mu * f < 1 := lt_of_le_of_lt hmf hf1
  have w906272 : mu * f ≤ Θ → (mu * f) ^ 7 ≤ max w176945 (Θ ^ 7) := fun h =>
    le_trans (pow_le_pow_left₀ zero_le h 7) (le_max_right _ _)
  have w749052 : f * L ^ 2 ≤ G ^ 2 → mu * f ≤ Θ := by
    intro h
    have h' : (mu * f) * (mu * L ^ 2) ≤ Θ * (mu * L ^ 2) := by
      calc (mu * f) * (mu * L ^ 2) = mu ^ 2 * (f * L ^ 2) := by rw [sq mu]; ac_rfl
        _ ≤ mu ^ 2 * G ^ 2 := by gcongr
        _ = (mu * G) ^ 2 := (mul_pow mu G 2).symm
        _ = Θ * (mu * L ^ 2) := by rw [hG, mul_assoc]
    exact le_of_mul_le_mul_right h' (zero_lt_iff.2 (mul_ne_zero w365311 hL2))
  have w204339 : f * L ^ 2 ≤ H2 ∨ f * L ^ 2 ≤ G ^ 2 ∨ f * L ^ 2 ≤ L * w934137 := by
    have w757149 : f ^ 2 * L ^ 2 < f * L ^ 2 := by
      have : f ^ 2 < f := by
        calc f ^ 2 = f * f := sq f
          _ < f * 1 := mul_lt_mul_of_pos_left hf1 (zero_lt_iff.2 w029106)
          _ = f := mul_one f
      exact mul_lt_mul_of_pos_right this (zero_lt_iff.2 hL2)
    have w473780 : w934137 ^ 2 ≤ L * w934137 := by
      calc w934137 ^ 2 = w934137 * w934137 := sq w934137
        _ ≤ L * w934137 := mul_le_mul' hT.le le_rfl
    have w451131 : f * L * w934137 ≤ L * w934137 := by
      rw [mul_assoc]; exact mul_le_of_le_one_left' hf1.le
    have key : f * L ^ 2 ≤ max (max H2 (max (G ^ 2) (L * w934137))) (f ^ 2 * L ^ 2) := by
      refine w932084.trans (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_)))))
      · exact le_max_of_le_left (le_max_left _ _)
      · refine hJ2.trans (max_le ?_ (max_le ?_ ?_))
        · exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
        · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right w473780))
        · rw [mul_pow]; exact le_max_right _ _
      · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right w473780))
      · exact le_max_right _ _
      · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right w451131))
      · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
    rcases le_max_iff.1 key with h | h
    · rcases le_max_iff.1 h with h | h
      · exact Or.inl h
      · rcases le_max_iff.1 h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    · exact absurd (lt_of_le_of_lt h w757149) (lt_irrefl _)
  have w789401 : w934137 ≠ 0 →
      L * (mu * w934137) ≤ max H0 (max ((mu * G) ^ 2) ((mu * f) ^ 2 * L ^ 2)) := by
    intro w404670
    have w459353 : mu * w934137 ≠ 0 := mul_ne_zero w365311 w404670
    have w179282 : L * (mu * w934137) ≠ 0 := mul_ne_zero hL w459353
    have w747348 : (mu * w934137) ^ 2 < L * (mu * w934137) := by
      calc (mu * w934137) ^ 2 = (mu * w934137) * (mu * w934137) := sq _
        _ < (mu * w934137) * L := mul_lt_mul_of_pos_left
            (lt_of_le_of_lt (mul_le_of_le_one_left' w952903) hT) (zero_lt_iff.2 w459353)
        _ = L * (mu * w934137) := mul_comm _ _
    have w583709 : mu * f * L * (mu * w934137) < L * (mu * w934137) := by
      calc mu * f * L * (mu * w934137) = (mu * f) * (L * (mu * w934137)) := by ac_rfl
        _ < 1 * (L * (mu * w934137)) := mul_lt_mul_of_pos_right w518759 (zero_lt_iff.2 w179282)
        _ = L * (mu * w934137) := one_mul _
    have hW : max ((mu * w934137) ^ 2) (mu * f * L * (mu * w934137)) < L * (mu * w934137) := max_lt w747348 w583709
    have w955569 : (mu * f * L) ^ 2 = (mu * f) ^ 2 * L ^ 2 := mul_pow _ _ 2
    have w759318 : w806956 ^ 2 ≤ max ((mu * f) ^ 2 * L ^ 2) ((mu * w934137) ^ 2) := by
      rw [← w955569]; exact w724349 w866059
    have w918407 : mu * f * L * w806956 ≤ max ((mu * f) ^ 2 * L ^ 2) (mu * f * L * (mu * w934137)) := by
      rcases le_max_iff.1 w866059 with h | h
      · refine le_max_of_le_left ?_
        calc mu * f * L * w806956 ≤ mu * f * L * (mu * f * L) := mul_le_mul' le_rfl h
          _ = (mu * f * L) ^ 2 := (sq _).symm
          _ = _ := w955569
      · exact le_max_of_le_right (mul_le_mul' le_rfl h)
    have key : L * (mu * w934137) ≤ max (max H0 (max ((mu * G) ^ 2) ((mu * f) ^ 2 * L ^ 2)))
        (max ((mu * w934137) ^ 2) (mu * f * L * (mu * w934137))) := by
      refine w648101.trans (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_))))
      · exact le_max_of_le_left (le_max_left _ _)
      · refine w632629.trans (max_le ?_ ?_)
        · exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
        · refine w759318.trans (max_le ?_ ?_)
          · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
          · exact le_max_of_le_right (le_max_left _ _)
      · refine w759318.trans (max_le ?_ ?_)
        · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
        · exact le_max_of_le_right (le_max_left _ _)
      · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
      · refine w918407.trans (max_le ?_ ?_)
        · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
        · exact le_max_of_le_right (le_max_right _ _)
    rcases le_max_iff.1 key with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt h hW) (lt_irrefl _)
  rcases w204339 with h | h | h
  · have h7 : (mu * f) ^ 7 * (L ^ 2) ^ 7 ≤ w176945 * (L ^ 2) ^ 7 := by
      calc (mu * f) ^ 7 * (L ^ 2) ^ 7 = (mu * (f * L ^ 2)) ^ 7 := by rw [← mul_pow, mul_assoc]
        _ ≤ (mu * H2) ^ 7 := by gcongr
        _ = mu ^ 3 * (mu ^ 4 * H2 ^ 7) := by
            rw [mul_pow, ← mul_assoc, ← pow_add]
        _ ≤ 1 * (w176945 * (L ^ 2) ^ 7) := mul_le_mul' (pow_le_one₀ zero_le w952903) N2
        _ = w176945 * (L ^ 2) ^ 7 := one_mul _
    exact le_trans (le_of_mul_le_mul_right h7 (zero_lt_iff.2 w528550)) (le_max_left _ _)
  · exact w906272 (w749052 h)
  · have w524057 : f * L ≤ w934137 := by
      have : (f * L) * L ≤ w934137 * L := by
        calc (f * L) * L = f * L ^ 2 := by rw [sq L, mul_assoc]
          _ ≤ L * w934137 := h
          _ = w934137 * L := mul_comm _ _
      exact le_of_mul_le_mul_right this (zero_lt_iff.2 hL)
    have w404670 : w934137 ≠ 0 := fun h0 => by
      rw [h0] at w524057
      exact mul_ne_zero w029106 hL (le_antisymm w524057 zero_le)
    rcases le_max_iff.1 (w789401 w404670) with h' | h'
    · have h7 : (mu * f) ^ 7 * (L ^ 2) ^ 7 ≤ w176945 * (L ^ 2) ^ 7 := by
        calc (mu * f) ^ 7 * (L ^ 2) ^ 7 = (mu * (f * L) * L) ^ 7 := by
              rw [← mul_pow]; congr 1; rw [sq L]; ac_rfl
          _ ≤ (L * (mu * w934137)) ^ 7 := by
              apply pow_le_pow_left₀ zero_le
              calc mu * (f * L) * L ≤ mu * w934137 * L := by gcongr
                _ = L * (mu * w934137) := by ac_rfl
          _ ≤ H0 ^ 7 := pow_le_pow_left₀ zero_le h' 7
          _ ≤ w176945 * (L ^ 2) ^ 7 * mu ^ 4 := w314287
          _ ≤ w176945 * (L ^ 2) ^ 7 := mul_le_of_le_one_right' (pow_le_one₀ zero_le w952903)
      exact le_trans (le_of_mul_le_mul_right h7 (zero_lt_iff.2 w528550)) (le_max_left _ _)
    · rcases le_max_iff.1 h' with h'' | h''
      · refine w906272 ?_
        have h3 : w934137 * (mu * L) ≤ (Θ * L) * (mu * L) := by
          calc w934137 * (mu * L) = L * (mu * w934137) := by ac_rfl
            _ ≤ (mu * G) ^ 2 := h''
            _ = (Θ * L) * (mu * L) := by rw [hG, sq           L]; ac_rfl
        have w933533 : w934137 ≤ Θ * L :=
          le_of_mul_le_mul_right h3 (zero_lt_iff.2 (mul_ne_zero w365311 hL))
        have hf : f ≤ Θ := le_of_mul_le_mul_right (w524057.trans w933533) (zero_lt_iff.2 hL)
        exact hmf.trans hf
      · exfalso
        have h4 : (mu * f) ^ 2 * L ^ 2 < L * (mu * w934137) := by
          calc (mu * f) ^ 2 * L ^ 2 = (mu * f) * (L * (mu * (f * L))) := by
                rw [sq (mu * f), sq L]; ac_rfl
            _ ≤ (mu * f) * (L * (mu * w934137)) := by gcongr
            _ < 1 * (L * (mu * w934137)) := mul_lt_mul_of_pos_right w518759
                (zero_lt_iff.2 (mul_ne_zero hL (mul_ne_zero w365311 w404670)))
            _ = L * (mu * w934137) := one_mul _
        exact absurd (lt_of_le_of_lt h'' h4) (lt_irrefl _)

theorem w555530 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ q : F → F} (w628094 : v090508 2 w δ) (frob : w702175 w δ q) (w503105 : w 2 ≠ 0)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hsum : b 0 + b 1 + b 2 + b 3 = 0)
    (hs0 : b 0 + b 1 ≠ 0) (h13 : w (b 1) ≤ w (b 3)) (hc : w (b 0 + b 1) < w (b 1))
    {L Θ w176945 : Γ} (hL : w (v407895 D (b 1 / b 3)) = L) (w262360 : L ≠ 0)
    (hT : w (v407895 D (b 0 / b 1)) < L)
    (h5 : w (b 1 * w793085 D δ b / lam D b) ^ 2 = Θ * w (b 1 / b 3))
    (w314287 : w (w057948 D δ q b) ^ 7 ≤ w176945 * (L ^ 2) ^ 7 * w (b 1 / b 3) ^ 4)
    (N2 : w (b 1 / b 3) ^ 4 * w (w057948 D δ q (w023256 b)) ^ 7 ≤ w176945 * (L ^ 2) ^ 7) :
    w ((b 0 + b 1) / b 3) ^ 7 ≤ max w176945 (Θ ^ 7) := by
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have w704676 : w (b 0) = w (b 1) := w651071 w hc
  have w498682 : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  have p1 : 0 < w (b 1) := (Valuation.pos_iff w).2 h1
  have w042049 : 0 < w (b 3) := (Valuation.pos_iff w).2 h3
  have w111874 : w (b 0 / b 1) = 1 := by rw [map_div₀, w704676, div_self p1.ne']
  have w952903 : w (b 1 / b 3) ≤ 1 := by rw [map_div₀, div_le_one₀ w042049]; exact h13
  have w365311 : w (b 1 / b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero h1 h3)
  have w029106 : w ((b 0 + b 1) / b 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero hs0 h1)
  have hf1 : w ((b 0 + b 1) / b 1) < 1 := by rw [map_div₀, div_lt_one₀ p1]; exact hc
  have eB : (b 0 + b 1) / b 3 = b 1 / b 3 * ((b 0 + b 1) / b 1) := by field_simp
  have w812121 : w ((b 0 + b 1) / b 3) = w (b 1 / b 3) * w ((b 0 + b 1) / b 1) := by rw [eB, map_mul]
  have w308160 : lam D b ≠ 0 := fun h => w262360 (by rw [← hL]; show w (lam D b) = 0; rw [h, map_zero])
  have w659517 : b 1 * w793085 D δ b = b 1 / b 3 * (b 1 * w793085 D δ b / (b 1 / b 3)) := by
    rw [mul_div_cancel₀ _ (div_ne_zero h1 h3)]
  have w781605 : b 1 * w793085 D δ b = b 1 * w793085 D δ b / lam D b * lam D b := by
    rw [div_mul_cancel₀ _ w308160]
  have hG : (w (b 1 / b 3) * w (b 1 * w793085 D δ b / (b 1 / b 3))) ^ 2 =
      Θ * w (b 1 / b 3) * L ^ 2 := by
    rw [← map_mul, ← w659517, w781605, map_mul, mul_pow, h5]
    show Θ * w (b 1 / b 3) * w (v407895 D (b 1 / b 3)) ^ 2 = _
    rw [hL]
  have w431667 : b 1 * w793085 D δ b = (b 0 + b 1) / b 3 * w403562 D δ (b 1 / b 3) ((b 0 + b 1) / b 3) := by
    unfold w793085; field_simp
  have hB0 : (b 0 + b 1) / b 3 ≠ 0 := div_ne_zero hs0 h3
  have w416294 : -b 1 / b 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have w144962 : w ((b 0 + b 1) / b 3) < 1 := by
    rw [w812121]; exact lt_of_le_of_lt (mul_le_of_le_one_left' w952903) hf1
  have w675690 : w (1 + (b 0 + b 1) / b 3) = 1 :=
    (w.map_add_eq_of_lt_left (x := 1) (y := (b 0 + b 1) / b 3) (by rw [map_one]; exact w144962)).trans
      (map_one w)
  have w250116 : 1 + (b 0 + b 1) / b 3 ≠ 0 := fun h => by
    rw [h, map_zero] at w675690; exact zero_ne_one w675690
  have w347293 : v407895 D (-b 1 / b 3) = v407895 D (b 1 / b 3) := by rw [neg_div, w187797]
  have w879500 : w (v407895 D (-b 1 / b 3)) = L := by rw [w347293, hL]
  have w465394 := w866481 D δ q b (a0 := b 0) (a1 := b 1) (a3 := b 3) rfl rfl rfl w416294 hB0 w250116
  have w446696 := w733161 D hb hs0
  have w190203 : w (q (-b 1 / b 3) / (-b 1 / b 3) ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2
      w416294)))]
    exact frob.bound _
  have w866059 : w ((b 0 + b 1) / b 3 * v407895 D ((b 0 + b 1) / b 3)) ≤
      max (w (b 1 / b 3) * w ((b 0 + b 1) / b 1) * L) (w (b 1 / b 3) * w (v407895 D (b 0 / b 1))) := by
    have e : (b 0 + b 1) / b 3 * v407895 D ((b 0 + b 1) / b 3) = (b 0 + b 1) / b 3 * v407895 D (-b 1 / b 3) +
        b 1 / b 3 * (b 0 / b 1 * v407895 D (b 0 / b 1)) := by rw [← w446696]; ring
    rw [e]
    refine (w.map_add _ _).trans (max_le_max (le_of_eq ?_) (le_of_eq ?_))
    · rw [map_mul, w812121, w879500]
    · rw [map_mul, map_mul, w111874, one_mul]
  have w632629 : w ((b 0 + b 1) / b 3 * w403562 D δ (-b 1 / b 3) ((b 0 + b 1) / b 3)) ^ 2 ≤
      max ((w (b 1 / b 3) * w (b 1 * w793085 D δ b / (b 1 / b 3))) ^ 2)
        (w ((b 0 + b 1) / b 3 * v407895 D ((b 0 + b 1) / b 3)) ^ 2) := by
    refine w724349 ?_
    have j := w869902 D w628094 w503105 (div_ne_zero h1 h3) hB0
    have e : (b 0 + b 1) / b 3 * w403562 D δ (-b 1 / b 3) ((b 0 + b 1) / b 3) =
        b 1 * w793085 D δ b + (b 0 + b 1) / b 3 * (w403562 D δ (-(b 1 / b 3)) ((b 0 + b 1) / b 3) -
          w403562 D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) := by rw [w431667, neg_div]; ring
    rw [e]
    refine (w.map_add _ _).trans (max_le_max (le_of_eq ?_) ?_)
    · rw [← map_mul, ← w659517]
    · rw [map_mul, map_mul]; exact mul_le_mul' le_rfl j
  have w648101 : L * (w (b 1 / b 3) * w (v407895 D (b 0 / b 1))) ≤
      max (w (w057948 D δ q b))
        (max (w ((b 0 + b 1) / b 3 * w403562 D δ (-b 1 / b 3) ((b 0 + b 1) / b 3)) ^ 2)
        (max (w ((b 0 + b 1) / b 3 * v407895 D ((b 0 + b 1) / b 3)) ^ 2)
        (max ((w (b 1 / b 3) * w ((b 0 + b 1) / b 1)) ^ 2 * L ^ 2)
          (w (b 1 / b 3) * w ((b 0 + b 1) / b 1) * L *
            w ((b 0 + b 1) / b 3 * v407895 D ((b 0 + b 1) / b 3)))))) := by
    have hX : L * (w (b 1 / b 3) * w (v407895 D (b 0 / b 1))) =
        w (v407895 D (-b 1 / b 3) * (b 1 / b 3 * (b 0 / b 1 * v407895 D (b 0 / b 1)))) := by
      rw [map_mul, map_mul, map_mul, w111874, one_mul, w879500]
    rw [hX]
    refine w160707 w (E := w057948 D δ q b * (1 + (b 0 + b 1) / b 3) ^ 2)
      (A1 := ((b 0 + b 1) / b 3 * w403562 D δ (-b 1 / b 3) ((b 0 + b 1) / b 3)) ^ 2)
      (A2 := q (-b 1 / b 3) / (-b 1 / b 3) ^ 2 * ((b 0 + b 1) / b 3 * v407895 D ((b 0 + b 1) / b 3)) ^ 2)
      (w800264 := q ((b 0 + b 1) / b 3) * v407895 D (-b 1 / b 3) ^ 2)
      (w029086 := (b 0 + b 1) / b 3 * v407895 D (-b 1 / b 3) * ((b 0 + b 1) / b 3 * v407895 D ((b 0 + b 1) / b 3)))
      (w771673 := 0) ?_ ?_ ?_
      ?_ ?_ ?_ ?_
    · rw [w465394, ← w446696]; ring
    · rw [map_mul, map_pow, w675690, one_pow, mul_one]; exact le_max_left _ _
    · rw [map_pow]; exact le_max_of_le_right (le_max_left _ _)
    · rw [map_mul, map_pow]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_))
      calc _ ≤ 1 * w ((b 0 + b 1) / b 3 * v407895 D ((b 0 + b 1) / b 3)) ^ 2 := mul_le_mul' w190203 le_rfl
        _ = _ := one_mul _
    · rw [map_mul, map_pow, w879500]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_)))
      refine mul_le_mul' ((frob.bound _).trans (le_of_eq ?_)) le_rfl
      rw [w812121]
    · rw [map_mul w ((b 0 + b 1) / b 3 * v407895 D (-b 1 / b 3)),
        map_mul w ((b 0 + b 1) / b 3) (v407895 D (-b 1 / b 3)), w812121, w879500]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
    · rw [map_zero]; exact zero_le
  have w347809 : (b 2 + b 3) / b 1 ≠ 0 := by rw [w498682]; exact div_ne_zero (neg_ne_zero.2 hs0) h1
  have w315701 : -b 3 / b 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 h3) h1
  have w121453 : w ((b 2 + b 3) / b 1) = w ((b 0 + b 1) / b 1) := by
    rw [w498682, neg_div, Valuation.map_neg]
  have w200305 : w (1 + (b 2 + b 3) / b 1) = 1 :=
    (w.map_add_eq_of_lt_left (x := 1) (y := (b 2 + b 3) / b 1)
      (by rw [map_one, w121453]; exact hf1)).trans
      (map_one w)
  have w385650 : 1 + (b 2 + b 3) / b 1 ≠ 0 := fun h => by
    rw [h, map_zero] at w200305; exact zero_ne_one w200305
  have w470927 : v407895 D (-b 3 / b 1) = -v407895 D (b 1 / b 3) := by
    rw [neg_div, w187797, w217165.w521431 D h3 h1,
      w217165.w521431 D h1 h3]
    ring
  have w535661 : w (v407895 D (-b 3 / b 1)) = L := by rw [w470927, Valuation.map_neg, hL]
  have E2 := w866481 D δ q (w023256 b) (a0 := b 2) (a1 := b 3) (a3 := b 1) rfl rfl rfl w315701
    w347809 w385650
  have w362322 := w408215 D hb hs0 hsum
  have w669484 : w ((b 2 + b 3) / b 1 * v407895 D ((b 2 + b 3) / b 1)) = w (v407895 D (b 0 / b 1)) := by
    rw [w362322, Valuation.map_neg, map_mul, w111874, one_mul]
  have w423175 : w (q (-b 3 / b 1) / (-b 3 / b 1) ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2
      w315701)))]
    exact frob.bound _
  have hJ2 : w ((b 2 + b 3) / b 1 * w403562 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1)) ^ 2 ≤
      max (w (b 1 * w793085 D δ b / (b 1 / b 3)) ^ 2)
        (max (w (v407895 D (b 0 / b 1)) ^ 2) ((w ((b 0 + b 1) / b 1) * L) ^ 2)) := by
    have j := w386863 D w628094 w503105 hb hs0 hsum
    rw [w669484, w121453, hL] at j
    have j' : w ((b 2 + b 3) / b 1 * w403562 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1)) ≤
        max (w (b 1 * w793085 D δ b / (b 1 / b 3)))
          (max (w (v407895 D (b 0 / b 1))) (w ((b 0 + b 1) / b 1) * L)) := by
      have e : (b 2 + b 3) / b 1 * w403562 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) =
          b 1 * w793085 D δ b / (b 1 / b 3) + ((b 2 + b 3) / b 1 * w403562 D δ (-b 3 / b 1)
            ((b 2 + b 3) / b 1) - b 1 * w793085 D δ b / (b 1 / b 3)) := by ring
      rw [e]
      exact (w.map_add _ _).trans (max_le_max le_rfl j)
    refine (w724349 j').trans (max_le_max le_rfl (w724349 le_rfl))
  have w932084 : w ((b 0 + b 1) / b 1) * L ^ 2 ≤
      max (w (w057948 D δ q (w023256 b))) (max (w ((b 2 + b 3) / b 1 * w403562 D δ (-b 3 / b 1)
        ((b 2 + b 3) / b 1)) ^ 2) (max (w (v407895 D (b 0 / b 1)) ^ 2)
        (max (w ((b 0 + b 1) / b 1) ^ 2 * L ^ 2)
          (max (w ((b 0 + b 1) / b 1) * L * w (v407895 D (b 0 / b 1)))
            (L * w (v407895 D (b 0 / b 1))))))) := by
    have hX : w ((b 0 + b 1) / b 1) * L ^ 2 =
        w (-((b 2 + b 3) / b 1 * v407895 D (-b 3 / b 1) ^ 2)) := by
      rw [Valuation.map_neg, map_mul, map_pow, w121453, w535661]
    rw [hX]
    refine w160707 w (E := w057948 D δ q (w023256 b) * (1 + (b 2 + b 3) / b 1) ^ 2)
      (A1 := ((b 2 + b 3) / b 1 * w403562 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1)) ^ 2)
      (A2 := q (-b 3 / b 1) / (-b 3 / b 1) ^ 2 * ((b 2 + b 3) / b 1 * v407895 D ((b 2 + b 3) / b 1)) ^ 2)
      (w800264 := q ((b 2 + b 3) / b 1) * v407895 D (-b 3 / b 1) ^ 2)
      (w029086 := (b 2 + b 3) / b 1 * v407895 D (-b 3 / b 1) * ((b 2 + b 3) / b 1 * v407895 D ((b 2 + b 3) / b 1)))
      (w771673 := v407895 D (-b 3 / b 1) * ((b 2 + b 3) / b 1 * v407895 D ((b 2 + b 3) / b 1))) ?_ ?_ ?_
      ?_ ?_ ?_ ?_
    · rw [E2]; ring
    · rw [map_mul, map_pow, w200305, one_pow, mul_one]; exact le_max_left _ _
    · rw [map_pow]; exact le_max_of_le_right (le_max_left _ _)
    · rw [map_mul, map_pow, w669484]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_))
      calc _ ≤ 1 * w (v407895 D (b 0 / b 1)) ^ 2 := mul_le_mul' w423175 le_rfl
        _ = _ := one_mul _
    · rw [map_mul, map_pow, w535661]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_)))
      refine mul_le_mul' ((frob.bound _).trans (le_of_eq ?_)) le_rfl
      rw [w121453]
    · rw [map_mul w ((b 2 + b 3) / b 1 * v407895 D (-b 3 / b 1)),
        map_mul w ((b 2 + b 3) / b 1) (v407895 D (-b 3 / b 1)), w121453, w535661, w669484]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_left _ _))))
    · rw [map_mul, w535661, w669484]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_right _ _))))
  rw [w812121]
  exact w127696 w262360 w029106 hf1 hT w952903 w365311 hG hJ2 w932084 w866059 w632629 w648101 w314287 N2

theorem w057747 : w176095 → w775528 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), w276563 D w δ q u L Θ → ∀ b ∈ [w859662 w u, w023256 (w859662 w u)], w (b 3) = n746359 w b →
      w ((b 0 + b 1) / b 3) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h b hb h3
  have hN := w428502 hG K F D u hu w δ q L Θ h
  obtain ⟨h2, w628094, frob, low, w247376, hnn, w980278, w262360, -, w181890, -, -, -⟩ := h
  have w383179 := (hN.2 b hb h3).2
  obtain ⟨π, hs⟩ : ∃ π : Perm (Fin 4), w859662 w u = u ∘ π :=
    ⟨_, w217165.w372266 w u⟩
  have hsn : ∀ i, w859662 w u i ≠ 0 := fun i => by rw [hs]; exact hu.ne _
  have w721173 := w217165.w071580 w u
  have hac : w023256 (w859662 w u) = u ∘ ⇑(π * (swap 0 2 * swap 1 3 : Perm (Fin 4))) := by
    rw [w217165.w960589, hs, Perm.coe_mul]; rfl
  have w824370 : w023256 (w023256 (w859662 w u)) = w859662 w u := by funext i; fin_cases i <;> rfl
  obtain ⟨σ, σ', w985405, w871732, w254759, h23, w605702, w995022⟩ : ∃ σ σ' : Perm (Fin 4), b = u ∘ σ ∧
      w023256 b = u ∘ σ' ∧ w (b 0) ≤ w (b 1) ∧ w (b 2) ≤ w (b 3) ∧ w (lam D b) = L ∧
      w439130.w559789.o153732 D w b = w439130.w559789.o153732 D w u := by
    simp at hb
    rcases hb with rfl | rfl
    · exact ⟨π, _, hs, hac, w721173.1, w721173.2, w980278, w217165.w626444 D w hu.ne⟩
    · refine ⟨_, π, hac, by rw [w824370, hs], w721173.2, w721173.1, ?_, ?_⟩
      · rw [w217165.w573253 D hsn, Valuation.map_neg, w980278]
      · rw [w217165.w034172, w217165.w626444 D w hu.ne]
  have w773264 : w439130.w559789.w897359 D b := by rw [w985405]; exact w217165.w568921 hu σ
  have w156631 : ∀ i, b i ≠ 0 := w773264.ne
  have hsum : b 0 + b 1 + b 2 + b 3 = 0 := by have := w773264.eq; rwa [Fin.sum_univ_four] at this
  have h13 : w (b 1) ≤ w (b 3) := by rw [h3]; exact w217165.w726496 w b 1
  by_cases hc : w (b 0 + b 1) < w (b 1)
  swap
  · rw [if_neg hc] at w383179
    have hle : w ((b 0 + b 1) / b 3) ≤ Θ := by
      rw [← w383179, map_div₀, map_div₀]
      exact div_le_div_of_nonneg_right ((w.map_add _ _).trans (max_le w254759 le_rfl)) zero_le
    exact (pow_le_pow_left₀ zero_le hle 7).trans (le_max_right _ _)
  rw [if_pos hc] at w383179
  have w277002 := w156631 0; have w747348 := w156631 1; have w583709 := w156631 2; have w462446 := w156631 3
  have w739633 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rw [map_ofNat, map_zero] at h
    exact h
  have w503105 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 w739633
  have hs0 : b 0 + b 1 ≠ 0 := w773264.off 0 1 (by decide)
  have hR : ∀ σ : Perm (Fin 4), w439130.w559789.w492462 D w δ (u ∘ σ) = w439130.w559789.w492462 D w δ u :=
    (hG.1.2.1 K F D u hu w δ q h2 w628094 frob).2.1
  have w923392 : w135607 D w δ q b := by rw [w985405]; exact w217165.w603939 hR low σ
  have w864969 : w439130.w559789.f670928 D w b = w439130.w559789.f670928 D w u := by
    rw [w985405]; exact w217165.w993674 D w u σ
  have w726960 : w439130.w559789.f670928 D w (w023256 b) = w439130.w559789.f670928 D w u := by
    rw [w871732]; exact w217165.w993674 D w u σ'
  have w596741 : w439130.w559789.o153732 D w b < w439130.w559789.f670928 D w b := by rw [w995022, w864969]; exact hnn
  have w704676 : w (b 0) = w (b 1) := w651071 w hc
  have w111874 : w (b 0 / b 1) = 1 := by
    rw [map_div₀, w704676, div_self ((Valuation.ne_zero_iff w).2 w747348)]
  have w903798 : w (b 1 / b 0) = 1 := by
    rw [map_div₀, w704676, div_self ((Valuation.ne_zero_iff w).2 w747348)]
  have w952903 : w (b 1 / b 3) ≤ 1 := by
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 w462446)]; exact h13
  have w718680 : w859662 w b = b := by
    unfold w859662; simp [not_lt.2 w254759, not_lt.2 h23]
  have hT : w (v407895 D (b 0 / b 1)) < L := by
    have hTi := (hG.1.2.2.2.2.2 K F D b w773264 w δ q h2 w628094 frob w923392 w596741).1
    have hH := (w693916 hG K F D b w773264 w δ q h2 w628094 frob w923392 w596741).2.2.1
    rw [hH, w718680, w605702, w217165.w225327 w w254759 h23 h3] at hTi
    have hpp : w439130.w559789.pp D w b 0 1 =
        w (b 0 / b 1 * (b 1 / b 3) ^ 2 * v407895 D (b 0 / b 1) ^ 7) := by
      unfold w439130.w559789.pp
      rw [← h3, ← map_pow w (b 3) 2, ← map_div₀]
      congr 1
      field_simp
    have hlt : w439130.w559789.pp D w b 0 1 < w (b 1 / b 3) ^ 2 * (w (b 1 / b 3) * L ^ 7) :=
      lt_of_le_of_lt (le_max_left _ _) hTi
    rw [hpp] at hlt
    simp only [map_mul, map_pow, w111874, one_mul] at hlt
    by_contra w112245
    rw [not_lt] at w112245
    have hle : w (b 1 / b 3) ^ 2 * (w (b 1 / b 3) * L ^ 7) ≤
        w (b 1 / b 3) ^ 2 * w (v407895 D (b 0 / b 1)) ^ 7 := by
      calc w (b 1 / b 3) ^ 2 * (w (b 1 / b 3) * L ^ 7) ≤ w (b 1 / b 3) ^ 2 * (1 * L ^ 7) := by
            gcongr
        _ = w (b 1 / b 3) ^ 2 * L ^ 7 := by rw [one_mul]
        _ ≤ w (b 1 / b 3) ^ 2 * w (v407895 D (b 0 / b 1)) ^ 7 := by gcongr
    exact absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)
  have w498682 : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  have w417024 : w (b 2) = w (b 3) := w651071 w (a := b 2) (b := b 3)
    (by rw [w498682, Valuation.map_neg]; exact lt_of_lt_of_le hc h13)
  have w939455 : w (b 2 / b 3) = 1 := by
    rw [map_div₀, w417024, div_self ((Valuation.ne_zero_iff w).2 w462446)]
  have w760130 : w (b 3 / b 2) = 1 := by
    rw [map_div₀, w417024, div_self ((Valuation.ne_zero_iff w).2 w462446)]
  have w426365 : w623087 D w b := ⟨w596741, hc, lt_of_lt_of_le hc h13⟩
  have w745417 : w623087 D w (w023256 b) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [w217165.w034172, w726960, w995022]; exact hnn
    · show w (b 2 + b 3) < w (b 3)
      rw [w498682, Valuation.map_neg]; exact lt_of_lt_of_le hc h13
    · show w (b 2 + b 3) < w (b 1)
      rw [w498682, Valuation.map_neg]; exact hc
  have hK : w 2 ^ 49 * w439130.w559789.w492462 D w δ u = (w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7) ^ 7 := by
    rw [w181890]; simp only [mul_pow, ← pow_mul, mul_assoc, Nat.reduceMul]
  have w105420 : w ((∏ i, b i) ^ 2 * (w057948 D δ q b / b 0) ^ 7 / b 0) ≤
      w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := w247376 σ (w057948 D δ q b / b 0)
    rw [← w985405, hK] at n
    have n' : w ((∏ i, b i) ^ 2 * (w057948 D δ q b / b 0) ^ 7 / b 0) ^ 7 ≤
        (w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7) ^ 7 := n (Or.inl ⟨w426365, rfl⟩)
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
  have w486047 : w ((b 2 * b 3 * b 0 * b 1) ^ 2 * (w057948 D δ q (w023256 b) / b 2) ^ 7 / b 2) ≤
      w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := w247376 σ' (w057948 D δ q (w023256 b) / w023256 b 0)
    rw [← w871732, hK] at n
    have n' := n (Or.inl ⟨w745417, rfl⟩)
    have hp : (∏ i, w023256 b i) = b 2 * b 3 * b 0 * b 1 := by rw [Fin.prod_univ_four]; rfl
    unfold v885041 at n'
    rw [hp] at n'
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
  have w314287 : w (w057948 D δ q b) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 * w (b 1 / b 3) ^ 4 := by
    have w679729 : w057948 D δ q b ^ 7 * ((b 1 / b 0) ^ 6 * (b 2 / b 3) ^ 2) =
        (∏ i, b i) ^ 2 * (w057948 D δ q b / b 0) ^ 7 / b 0 * (b 1 / b 3) ^ 4 := by
      rw [Fin.prod_univ_four]; field_simp
    have := congrArg w w679729
    simp only [map_mul, map_pow, w903798, w939455, one_pow, mul_one] at this
    rw [this]; exact mul_le_mul' w105420 le_rfl
  have N2 : w (b 1 / b 3) ^ 4 * w (w057948 D δ q (w023256 b)) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have w679729 : (b 1 / b 3) ^ 4 * w057948 D δ q (w023256 b) ^ 7 * ((b 0 / b 1) ^ 2 * (b 3 / b 2) ^ 6) =
        (b 2 * b 3 * b 0 * b 1) ^ 2 * (w057948 D δ q (w023256 b) / b 2) ^ 7 / b 2 := by
      field_simp
    have := congrArg w w679729
    simp only [map_mul, map_pow, w111874, w760130, one_pow, mul_one] at this
    rw [this]; exact w486047
  exact w555530 D w628094 frob w503105 w156631 hsum hs0 h13 hc w605702 w262360 hT w383179 w314287 N2

theorem w082158 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ((w859662 w v 0 = v 0 ∧ w859662 w v 1 = v 1) ∨ (w859662 w v 0 = v 1 ∧ w859662 w v 1 = v 0)) ∧
    ((w859662 w v 2 = v 2 ∧ w859662 w v 3 = v 3) ∨ (w859662 w v 2 = v 3 ∧ w859662 w v 3 = v 2)) ∧
    w (w859662 w v 0) ≤ w (w859662 w v 1) ∧ w (w859662 w v 2) ≤ w (w859662 w v 3) := by
  unfold w859662
  by_cases h1 : w (v 1) < w (v 0) <;> by_cases h3 : w (v 3) < w (v 2) <;>
    simp [h1, h3, Function.comp, Equiv.swap_apply_def] <;>
    first | exact le_of_lt h1 | exact le_of_lt h3 | exact not_lt.1 h1 | exact not_lt.1 h3 |
      exact ⟨le_of_lt h1, le_of_lt h3⟩ | exact ⟨not_lt.1 h1, le_of_lt h3⟩ |
      exact ⟨le_of_lt h1, not_lt.1 h3⟩ | exact ⟨not_lt.1 h1, not_lt.1 h3⟩

theorem w742363 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (w254759 : w (s 0) ≤ w (s 1)) (w713276 : ∀ i, s i ≠ 0)
    (hL : w (lam D s) ≠ 0) (hT : w (v407895 D (s 0 / s 1)) ≤ w (s 1 / s 3) * w (lam D s)) :
    w (s 0 / s 1 * w563421 D s ^ 7) ≤ w (s 1 / s 3) ^ 7 := by
  have h1 : w (s 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (w713276 1)
  have w262360 : 0 < w (lam D s) := zero_lt_iff.2 hL
  have hr : w (s 0 / s 1) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ w254759 zero_le'
  have ht : w (w563421 D s) ≤ w (s 1 / s 3) := by
    unfold w563421; rw [map_div₀]; exact div_le_of_le_mul₀ zero_le' zero_le' hT
  rw [map_mul, map_pow]
  calc w (s 0 / s 1) * w (w563421 D s) ^ 7 ≤ 1 * w (s 1 / s 3) ^ 7 :=
        mul_le_mul' hr (pow_le_pow_left₀ zero_le' ht 7)
    _ = w (s 1 / s 3) ^ 7 := one_mul _


theorem w390193 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {v : Fin 4 → F} (w573381 : w439130.w559789.w897359 D v) (σ : Perm (Fin 4)) :
    w439130.w559789.w897359 D (v ∘ σ) where
  eq := by
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ v]; exact w573381.eq
  ne i := w573381.ne (σ i)
  off i j hij := w573381.off (σ i) (σ j) (fun h => hij (σ.injective h))
  w727026 := by
    obtain ⟨i, j, h⟩ := w573381.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w120330 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (v ∘ σ) = n746359 w v := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((v ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem w271722 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : v407895 D g⁻¹ = -v407895 D g := by
  unfold v407895
  by_cases hg : g = 0
  · simp [hg]
  · rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem w846880 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4) :
    pp D w v i j = pp D w v j i := by
  unfold pp
  have h : v j / v i = (v i / v j)⁻¹ := (inv_div _ _).symm
  rw [h, w271722, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg,
    mul_comm (v j) (v i)]

theorem w683569 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (v ∘ σ) i j = pp D w v (σ i) (σ j) := by
  unfold pp
  rw [w120330]
  rfl

theorem w364661 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (σ : Perm (Fin 4)) :
    w439130.w559789.f670928 D w (v ∘ σ) = w439130.w559789.f670928 D w v := by
  unfold w439130.w559789.f670928
  simp only [w683569]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this

theorem w242148 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ∃ π : Perm (Fin 4), w859662 w v = v ∘ π ∧ ((π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0)) ∧
      ((π 2 = 2 ∧ π 3 = 3) ∨ (π 2 = 3 ∧ π 3 = 2)) := by
  unfold w859662
  split_ifs
  · exact ⟨swap 0 1 * swap 2 3, rfl, by decide, by decide⟩
  · exact ⟨swap 0 1 * 1, rfl, by decide, by decide⟩
  · exact ⟨1 * swap 2 3, rfl, by decide, by decide⟩
  · exact ⟨1 * 1, rfl, by decide, by decide⟩


theorem w336702 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v407895 D (x * y) = v407895 D x + v407895 D y := by
  unfold v407895
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem w235204 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x : F} (hx : x ≠ 0) : x * v407895 D x = D x := by
  unfold v407895
  exact mul_div_cancel₀ _ hx

theorem w522074 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (w050337 : w439130.w559789.w897359 D s)
    (h23 : w (s 2) = w (s 3)) :
    w (v407895 D (s 0 / s 3)) ≤ max (w (v407895 D (s 0 / s 1))) (w (v407895 D (s 1 / s 3))) ∧
    w (v407895 D (s 2 / s 3)) ≤ max (w (s 0 / s 3) * w (v407895 D (s 0 / s 3)))
      (w (s 1 / s 3) * w (v407895 D (s 1 / s 3))) := by
  have h0 := w050337.ne 0
  have h1 := w050337.ne 1
  have h3 := w050337.ne 3
  have ha0 : s 0 / s 3 ≠ 0 := div_ne_zero h0 h3
  have w055743 : s 1 / s 3 ≠ 0 := div_ne_zero h1 h3
  refine ⟨?_, ?_⟩
  · have hab : s 0 / s 3 = (s 0 / s 1) * (s 1 / s 3) := by
      field_simp
    rw [hab, w336702 D (div_ne_zero h0 h1) (div_ne_zero h1 h3)]
    exact Valuation.map_add _ _ _
  · have hc : s 2 / s 3 = -1 - s 0 / s 3 - s 1 / s 3 := by
      have := w050337.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    have w466624 : w (s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 h3
    have hwc : w (s 2 / s 3) = 1 := by
      rw [map_div₀, h23, div_self w466624]
    have w058356 : D (s 2 / s 3) = -(D (s 0 / s 3) + D (s 1 / s 3)) := by
      rw [hc, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero]
      ring
    have hom : v407895 D (s 2 / s 3) = D (s 2 / s 3) / (s 2 / s 3) := rfl
    rw [hom, map_div₀, hwc, div_one, w058356, Valuation.map_neg,
      ← w235204 D ha0, ← w235204 D w055743]
    refine (Valuation.map_add _ _ _).trans ?_
    rw [Valuation.map_mul, Valuation.map_mul]

theorem w000449 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v407895 D (x / y) = v407895 D x - v407895 D y := by
  unfold v407895
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem w224198 {x y z : Γ} (h : x ≤ max y z) : x ^ 7 ≤ max (y ^ 7) (z ^ 7) := by
  rcases le_max_iff.1 h with h | h
  · exact le_trans (pow_le_pow_left₀ zero_le h 7) (le_max_left _ _)
  · exact le_trans (pow_le_pow_left₀ zero_le h 7) (le_max_right _ _)

theorem w953890 {a : Γ} (ha : a ≤ 1) : a ^ 7 ≤ a := by
  calc a ^ 7 = a * a ^ 6 := pow_succ' a 6
    _ ≤ a * 1 := mul_le_mul' le_rfl (pow_le_one' ha 6)
    _ = a := mul_one a

theorem w618374 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (w050337 : w439130.w559789.w897359 D s) (h2 : w 2 < 1) (w254759 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s) :
    v081207 w s = w (s 1 / s 3) ∧ pp D w s 1 3 = w (s 1 / s 3) * w (lam D s) ^ 7 ∧
    pp D w s 0 1 = w (s 0 / s 3) * w (s 1 / s 3) * w (v407895 D (s 0 / s 1)) ^ 7 ∧
    w439130.w559789.f670928 D w s ≤ max (w (s 1 / s 3) * w (lam D s) ^ 7) (w (s 0 / s 3) * w (v407895 D (s 0 / s 1)) ^ 7) :=
      by
  have w713276 := w050337.ne
  have hle : ∀ i, w (s i) ≤ n746359 w s := fun i =>
    Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ i)
  have hN : 0 < n746359 w s := by rw [← h3s]; exact (Valuation.pos_iff w).2 (w713276 3)
  have w595136 : n746359 w s ≠ 0 := ne_of_gt hN
  have hr : ∀ i, w (s i / s 3) = w (s i) / n746359 w s := fun i => by rw [map_div₀, h3s]
  have hom : ∀ i j, v407895 D (s i / s j) = v407895 D (s i) - v407895 D (s j) := fun i j =>
    w000449 D (w713276 i) (w713276 j)
  have hpp : ∀ i j, pp D w s i j =
      w (s i / s 3) * w (s j / s 3) * w (v407895 D (s i) - v407895 D (s j)) ^ 7 := by
    intro i j
    unfold pp
    rw [hr, hr, ← hom, map_mul, map_mul, map_pow, div_mul_div_comm, div_mul_eq_mul_div, sq]
  have w367731 : w (s 2 / s 3) = 1 := by rw [hr, h2s, div_self w595136]
  have w347094 : w (s 3 / s 3) = 1 := by rw [hr, h3s, div_self w595136]
  have hμ : w (s 1 / s 3) ≤ 1 := by
    rw [hr, div_le_one₀ hN]
    exact hle 1
  have w232870 : w (s 0 / s 3) ≤ w (s 1 / s 3) := by
    rw [hr, hr, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' w254759 le_rfl
  have hα : w (s 0 / s 3) ≤ 1 := le_trans w232870 hμ
  have w890153 : v081207 w s = w (s 1 / s 3) := by
    unfold v081207
    rw [max_eq_right w254759, h2s, h3s, max_self, min_eq_left (hle 1), hr]
  refine ⟨w890153, ?_, ?_, ?_⟩
  · rw [hpp, w347094, mul_one, ← hom]; rfl
  · rw [hpp, ← hom]
  · obtain ⟨hP, hC⟩ := w522074 D w s w050337 (h2s.trans h3s.symm)
    simp only [hom] at hP hC
    set α := w (s 0 / s 3) with w283081
    set μ := w (s 1 / s 3) with w795119
    set T := w (v407895 D (s 0) - v407895 D (s 1)) with w954161
    set L := w (v407895 D (s 1) - v407895 D (s 3)) with w842274
    set P := w (v407895 D (s 0) - v407895 D (s 3)) with w799076
    set C := w (v407895 D (s 2) - v407895 D (s 3)) with w517777
    have w605702 : w (lam D s) = L := by unfold lam; rw [hom]
    have w404670 : w (v407895 D (s 0 / s 1)) = T := by rw [hom]
    rw [w605702, w404670]
    set B := max (μ * L ^ 7) (α * T ^ 7) with hB
    have hαx : ∀ x, x ≤ max T L → α * x ^ 7 ≤ B := by
      intro x hx
      rcases le_max_iff.1 hx with h | h
      · exact le_trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) (le_max_right _ _)
      · exact le_trans (mul_le_mul' w232870 (pow_le_pow_left₀ zero_le h 7)) (le_max_left _ _)
    have hC' : C ≤ max (α * T) (μ * L) := by
      refine le_trans hC (max_le ?_ (le_max_right _ _))
      rcases le_max_iff.1 hP with h | h
      · exact le_trans (mul_le_mul' le_rfl h) (le_max_left _ _)
      · exact le_trans (mul_le_mul' w232870 h) (le_max_right _ _)
    have w910092 : α * T ≤ T := mul_le_of_le_one_left' hα
    have w283896 : μ * L ≤ L := mul_le_of_le_one_left' hμ
    have w817849 : C ≤ max T L := le_trans hC' (max_le_max w910092 w283896)
    have w574193 : w (v407895 D (s 0) - v407895 D (s 2)) ≤ max T L := by
      have : v407895 D (s 0) - v407895 D (s 2) = (v407895 D (s 0) - v407895 D (s 3)) - (v407895 D (s 2) - v407895 D (s 3)) := by
        ring
      rw [this]; exact le_trans (w.map_sub _ _) (max_le hP w817849)
    have h12 : w (v407895 D (s 1) - v407895 D (s 2)) ≤ max L (α * T) := by
      have : v407895 D (s 1) - v407895 D (s 2) = (v407895 D (s 1) - v407895 D (s 3)) - (v407895 D (s 2) - v407895 D (s 3)) := by
        ring
      rw [this]
      refine le_trans (w.map_sub _ _) (max_le (le_max_left _ _) (le_trans hC' ?_))
      exact max_le (le_max_right _ _) (le_trans w283896 (le_max_left _ _))
    have w416749 : α * μ * T ^ 7 ≤ B := by
      rw [mul_right_comm]
      exact le_trans (mul_le_of_le_one_right' hμ) (le_max_right _ _)
    have w743126 : α * 1 * P ^ 7 ≤ B := by rw [mul_one]; exact hαx P hP
    have w891427 : α * 1 * w (v407895 D (s 0) - v407895 D (s 2)) ^ 7 ≤ B := by rw [mul_one]; exact hαx _ w574193
    have w603971 : μ * 1 * L ^ 7 ≤ B := by rw [mul_one]; exact le_max_left _ _
    have w184759 : 1 * 1 * C ^ 7 ≤ B := by
      rw [one_mul, one_mul]
      refine le_trans (w224198 hC') (max_le ?_ ?_)
      · rw [mul_pow]
        exact le_trans (mul_le_mul' (w953890 hα) le_rfl) (le_max_right _ _)
      · rw [mul_pow]
        exact le_trans (mul_le_mul' (w953890 hμ) le_rfl) (le_max_left _ _)
    have w928704 : μ * 1 * w (v407895 D (s 1) - v407895 D (s 2)) ^ 7 ≤ B := by
      rw [mul_one]
      refine le_trans (mul_le_mul' le_rfl (w224198 h12)) ?_
      rcases max_cases (L ^ 7) ((α * T) ^ 7) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · exact le_max_left _ _
      · rw [mul_pow]
        refine le_trans (mul_le_of_le_one_left' hμ) ?_
        exact le_trans (mul_le_mul' (w953890 hα) le_rfl) (le_max_right _ _)
    have hsym : ∀ i j, pp D w s j i = pp D w s i j := by
      intro i j; rw [hpp, hpp, mul_comm (w (s j / s 3)), Valuation.map_sub_swap]
    have hdiag : ∀ i, pp D w s i i ≤ B := by
      intro i; rw [hpp, sub_self, map_zero, zero_pow (by norm_num), mul_zero]; exact zero_le
    have w248954 : pp D w s 0 1 ≤ B := by rw [hpp]; exact w416749
    have w308836 : pp D w s 0 2 ≤ B := by rw [hpp, w367731]; exact w891427
    have w061671 : pp D w s 0 3 ≤ B := by rw [hpp, w347094]; exact w743126
    have w967918 : pp D w s 1 2 ≤ B := by rw [hpp, w367731]; exact w928704
    have w210787 : pp D w s 1 3 ≤ B := by rw [hpp, w347094]; exact w603971
    have w959590 : pp D w s 2 3 ≤ B := by rw [hpp, w367731, w347094]; exact w184759
    unfold w439130.w559789.f670928
    refine Finset.sup_le fun c _ => ?_
    obtain ⟨i, j⟩ := c
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hdiag _
      | exact w248954 | exact w308836 | exact w061671 | exact w967918 | exact w210787 | exact w959590
      | (rw [hsym]; first | exact w248954 | exact w308836 | exact w061671 | exact w967918 | exact w210787 | exact w959590)

theorem w144164 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (w050337 : w439130.w559789.w897359 D s) (h2 : w 2 < 1) (w254759 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s)
    (hnn : w439130.w559789.o153732 D w s < v081207 w s ^ 2 * w439130.w559789.f670928 D w s) :
    w439130.w559789.f670928 D w s = w (s 1 / s 3) * w (lam D s) ^ 7 ∧ v081207 w s = w (s 1 / s 3) ∧ w (s 0 / s 3) * w
      (v407895 D (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7 := by
  obtain ⟨w890153, h13, w791923, hep⟩ :=
    w618374 D w s w050337 h2 w254759 h2s h3s
  set μ := w (s 1 / s 3) with hμ
  have hμ1 : μ ≤ 1 := by
    rw [hμ, map_div₀, h3s]
    have hpos : 0 < n746359 w s := lt_of_lt_of_le ((Valuation.pos_iff w).2 (w050337.ne 1))
      (Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1))
    rw [div_le_one₀ hpos]
    exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have w166699 : μ * w (lam D s) ^ 7 ≤ w439130.w559789.f670928 D w s := by
    rw [← h13]; unfold w439130.w559789.f670928
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w s c.1 c.2)
      (Finset.mem_univ ((1 : Fin 4), (3 : Fin 4)))
  have w384432 : w (s 0 / s 3) * μ * w (v407895 D (s 0 / s 1)) ^ 7 ≤ w439130.w559789.o153732 D w s := by
    rw [← w791923]; unfold w439130.w559789.o153732; exact le_max_left _ _
  have hab : w (s 0 / s 3) * w (v407895 D (s 0 / s 1)) ^ 7 ≤ μ * w (lam D s) ^ 7 := by
    by_contra hnlt
    have hlt := lt_of_not_ge hnlt
    have w253262 : w439130.w559789.f670928 D w s ≤ w (s 0 / s 3) * w (v407895 D (s 0 / s 1)) ^ 7 :=
      le_trans hep (max_le hlt.le le_rfl)
    have hc : v081207 w s ^ 2 * w439130.w559789.f670928 D w s ≤ w439130.w559789.o153732 D w s := by
      rw [w890153]
      calc μ ^ 2 * w439130.w559789.f670928 D w s = μ * (μ * w439130.w559789.f670928 D w s) := by rw [pow_two, mul_assoc]
        _ ≤ 1 * (μ * w439130.w559789.f670928 D w s) := mul_le_mul_left hμ1 _
        _ = μ * w439130.w559789.f670928 D w s := one_mul _
        _ ≤ μ * (w (s 0 / s 3) * w (v407895 D (s 0 / s 1)) ^ 7) := mul_le_mul_right               w253262 _
        _ = w (s 0 / s 3) * μ * w (v407895 D (s 0 / s 1)) ^ 7 := by
          rw [← mul_assoc, mul_comm μ]
        _ ≤ w439130.w559789.o153732 D w s := w384432
    exact absurd hnn (not_lt.2 hc)
  refine ⟨le_antisymm (le_trans hep (max_le le_rfl hab)) w166699, w890153, hab⟩

theorem w206594 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (s : Fin 4 → F) (w050337 : w439130.w559789.w897359 D s) (h2 : w 2 < 1)
    (w254759 : w (s 0) ≤ w (s 1)) (h1 : w (s 1) < n746359 w s)
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s)
    (w752278 : ¬ w623087 D w s) (hz : w439130.w559789.w492462 D w δ s = w439130.w559789.w450672 D w δ s)
    (w181890 : w439130.w559789.w492462 D w δ s = (v081207 w s * w439130.w559789.f670928 D w s) ^ 14) (w890153 : v081207 w s = w (s 1 / s 3))
    (hep : w439130.w559789.f670928 D w s = w (s 1 / s 3) * w (lam D s) ^ 7) (hL : w (lam D s) ≠ 0) :
    w (s 0 / s 3) * w (w403562 D δ (s 3 / s 1) (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7 := by
  have w713276 := w050337.ne
  have w143865 : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (w713276 i)
  have hA : n746359 w s ≠ 0 := by rw [← h3s]; exact w143865 3
  have w921895 : 0 < n746359 w s := zero_lt_iff.2 hA
  have hμ : w (s 1 / s 3) ≠ 0 := by rw [map_div₀]; exact div_ne_zero (w143865 1) (w143865 3)
  have w966046 : v081207 w s * w439130.w559789.f670928 D w s ≠ 0 := by
    rw [w890153, hep]; exact mul_ne_zero hμ (mul_ne_zero hμ (pow_ne_zero _ hL))
  have hz' : (v081207 w s * w439130.w559789.f670928 D w s) ^ 6 * w439130.w559789.w541482 D w δ s ^ 8 ≤
      (v081207 w s * w439130.w559789.f670928 D w s) ^ 6 * (v081207 w s * w439130.w559789.f670928 D w s) ^ 8 := by
    rw [← pow_add, ← w181890, hz]
    unfold w439130.w559789.w450672
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have w943473 := (mul_le_mul_iff_right₀ (zero_lt_iff.2 (pow_ne_zero 6 w966046))).1 hz'
  have hjs : w439130.w559789.w541482 D w δ s ≤ v081207 w s * w439130.w559789.f670928 D w s :=
    (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).1 w943473
  have h0 : w (s 0) ≠ n746359 w s :=
    ne_of_lt (lt_of_le_of_lt w254759 h1)
  have e0 : w023256 s 0 = s 2 := rfl
  have e1 : w023256 s 1 = s 3 := rfl
  have e2 : w023256 s 2 = s 0 := rfl
  have w694113 : w023256 s 3 = s 1 := rfl
  have hle : ∀ j, w (s j) ≤ n746359 w s := fun j =>
    Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ j)
  have hnA : n746359 w (w023256 s) = n746359 w s := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · exact (congrArg w e0).le.trans (hle 2)
      · exact (congrArg w e1).le.trans (hle 3)
      · exact (congrArg w e2).le.trans (hle 0)
      · exact (congrArg w w694113).le.trans (hle 1)
    · rw [← h3s, ← e1]
      exact Finset.le_sup (f := fun i => w (w023256 s i)) (Finset.mem_univ 1)
  unfold w439130.w559789.w541482 at hjs
  rw [if_neg w752278, if_neg h0] at hjs
  unfold w648164 at hjs
  rw [hnA, w890153, hep, Fin.prod_univ_four, e0, e1, e2, w694113] at hjs
  have h4 : n746359 w s ^ 4 = w (s 2 * s 3 ^ 3) := by
    rw [map_mul, map_pow, h2s, h3s, ← pow_succ']
  rw [h4, ← map_div₀] at hjs
  have hF : s 2 * s 3 * s 0 * s 1 * w403562 D δ (s 3 / s 1) (s 0 / s 1) ^ 7 / (s 2 * s 3 ^ 3) =
      s 0 / s 3 * w403562 D δ (s 3 / s 1) (s 0 / s 1) ^ 7 * (s 1 / s 3) := by
    have := w713276 2
    have := w713276 3
    field_simp
  rw [hF, map_mul, ← mul_assoc, mul_right_comm (w (s 1 / s 3)) (w (s 1 / s 3))] at hjs
  have hfin := (mul_le_mul_iff_left₀ (zero_lt_iff.2 hμ)).1 hjs
  rw [map_mul, map_pow] at hfin
  exact hfin

theorem w539368 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : v090508 2 w δ) :
    (∀ a b, w (δ (a + b) - δ a - δ b) ≤ w 2 * max (w a) (w b)) ∧
    ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b) := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have := hap.add a b
    simpa only [Nat.cast_ofNat] using this
  · have := hap.mul a b
    simpa only [Nat.cast_ofNat] using this

theorem w596669 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : v090508 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  obtain ⟨w081924, hmul⟩ := w539368 hap
  have h0 : δ 0 = 0 := by
    have := hmul 0 0
    simpa using this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simpa using this
  have hm : w (δ (-1)) ≤ w 2 := by
    have := w081924 1 (-1)
    rw [add_neg_cancel, h0, w.map_neg 1, max_self, w.map_one, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact Valuation.map_sub_le _ (by rwa [Valuation.map_neg]) h1
  exact ⟨h0, h1, hm⟩

theorem w213776 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : v090508 2 w δ) {g : F} (hg : g ≠ 0) :
    ∃ e, w e ≤ w 2 ∧ δ (-g) / (-g) = δ g / g + e := by
  obtain ⟨-, -, hm⟩ := w596669 hap
  have hY := (w539368 hap).2 (-1) g
  rw [w.map_neg 1, w.map_one, one_mul, neg_one_mul] at hY
  refine ⟨-(δ (-g) + δ g) / g, ?_, by field_simp; ring⟩
  have key : w (δ (-g) + δ g) ≤ w 2 * w g := by
    have e : δ (-g) + δ g = (δ (-g) - -1 * δ g - g * δ (-1)) + g * δ (-1) := by ring
    rw [e]
    refine Valuation.map_add_le _ hY ?_
    rw [map_mul, mul_comm (w 2)]
    exact mul_le_mul' le_rfl hm
  rw [map_div₀, Valuation.map_neg]
  exact div_le_of_le_mul₀ zero_le' zero_le' key

theorem w564966 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : v090508 2 w δ) {g : F} (hg : g ≠ 0) :
    ∃ e, w e ≤ w 2 ∧ δ (1 / g) / (1 / g) = -(δ g / g) + e := by
  obtain ⟨-, h1, -⟩ := w596669 hap
  have hY := (w539368 hap).2 g (1 / g)
  have hg1 : g * (1 / g) = 1 := mul_one_div_cancel hg
  have hw1 : w g * w (1 / g) = 1 := by rw [← map_mul, hg1, map_one]
  rw [hw1, mul_one, hg1] at hY
  refine ⟨δ (1 / g) / (1 / g) + δ g / g, ?_, by ring⟩
  have e : δ (1 / g) / (1 / g) + δ g / g = δ 1 - (δ 1 - g * δ (1 / g) - 1 / g * δ g) := by
    rw [div_div_eq_mul_div, div_one]; ring
  rw [e]
  exact Valuation.map_sub_le _ h1 hY

theorem w011127 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : v090508 2 w δ) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ e, w e ≤ w 2 ∧ δ (a * b) / (a * b) = δ a / a + δ b / b + e := by
  have hY := (w539368 hap).2 a b
  refine ⟨(δ (a * b) - a * δ b - b * δ a) / (a * b), ?_, by field_simp; ring⟩
  rw [map_div₀, map_mul]
  exact div_le_of_le_mul₀ zero_le' zero_le' hY

theorem w343217 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    v407895 D (a * b) = v407895 D a + v407895 D b := by
  unfold v407895
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem w477730 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) :
    v407895 D (-g) = v407895 D g ∧ v407895 D (1 / g) = -v407895 D g := by
  refine ⟨by unfold v407895; rw [D.map_neg, neg_div_neg_eq], ?_⟩
  have h := w343217 D hg (one_div_ne_zero hg)
  rw [mul_one_div_cancel hg] at h
  have h1 : v407895 D 1 = 0 := by unfold v407895; rw [D.map_one_eq_zero, zero_div]
  rw [h1] at h
  linear_combination -h

theorem w534476 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a b : F) :
    symbol D δ a b = δ a / a * v407895 D b - δ b / b * v407895 D a := by
  unfold symbol v407895
  ring


theorem w020263 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) :
    w (w403562 D δ (-g) (-h) + w403562 D δ (1 / g) (h / g)) ≤ max (w (v407895 D g)) (w (v407895 D h)) ∧
    w (w403562 D δ (-g) h - w403562 D δ g h) ≤ w (v407895 D h) := by
  have w157548 : ∀ (x : F) (M : Γ), w x ≤ w 2 * M → w (x / 2) ≤ M := by
    intro x M hx
    rw [map_div₀]
    exact div_le_of_le_mul₀ zero_le' zero_le' (by rwa [mul_comm] at hx)
  have w220495 : ∀ (e x : F) (M : Γ), w e ≤ w 2 → w x ≤ M → w (e * x) ≤ w 2 * M := by
    intro e x M he hx
    rw [map_mul]
    exact mul_le_mul' he hx
  obtain ⟨e1, he1, w239942⟩ := w213776 hap hg
  obtain ⟨e2, w441559, w667311⟩ := w213776 hap hh
  obtain ⟨w694113, w166399, w491648⟩ := w564966 hap hg
  obtain ⟨w574061, w337467, w356582⟩ := w011127 hap hh (one_div_ne_zero hg)
  obtain ⟨w122121, w144416⟩ := w477730 D hg
  obtain ⟨w687105, -⟩ := w477730 D hh
  have w537549 := w343217 D hh (one_div_ne_zero hg)
  have w998494 : w (v407895 D g) ≤ max (w (v407895 D g)) (w (v407895 D h)) := le_max_left _ _
  have w240610 : w (v407895 D h) ≤ max (w (v407895 D g)) (w (v407895 D h)) := le_max_right _ _
  constructor
  · unfold w403562
    rw [← add_div]
    apply w157548
    have key : symbol D δ (-g) (-h) + symbol D δ (1 / g) (h / g) =
        e1 * v407895 D h - e2 * v407895 D g + w694113 * v407895 D h + w574061 * v407895 D g := by
      rw [div_eq_mul_one_div h g, w534476, w534476,
        w239942, w667311, w356582, w491648, w537549, w144416, w122121, w687105]
      ring
    rw [key]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · exact w220495 _ _ _ he1 w240610
    · exact w220495 _ _ _ w441559 w998494
    · exact w220495 _ _ _ w166399 w240610
    · exact w220495 _ _ _ w337467 w998494
  · unfold w403562
    rw [← sub_div]
    apply w157548
    have key : symbol D δ (-g) h - symbol D δ g h = e1 * v407895 D h := by
      rw [w534476, w534476, w239942, w122121]
      ring
    rw [key]
    exact w220495 _ _ _ he1 le_rfl

theorem w291411 {a b : Γ} (h : a ^ 7 < b ^ 7) : a < b := by
  by_contra hc
  exact absurd h (not_lt.2 (pow_le_pow_left₀ zero_le (not_lt.1 hc) 7))

theorem w674702 {α μ L T J x : Γ} (w232870 : α ≤ μ) (hμ : μ < 1) (hL : L ≠ 0)
    (hT : μ * L < T) (hB : α * T ^ 7 ≤ μ * L ^ 7) (w513829 : α * J ^ 7 ≤ μ * L ^ 7)
    (hx : x ≤ J ∨ x ≤ T ∨ x ≤ L) : α * x ^ 2 < L * T := by
  have w262360 : 0 < L := zero_lt_iff.2 hL
  have hα1 : α < 1 := lt_of_le_of_lt w232870 hμ
  have w150875 : α * L < T := lt_of_le_of_lt (mul_le_mul_left w232870 L) hT
  have w404670 : 0 < T := lt_of_le_of_lt zero_le hT
  have w916902 : α * L ^ 2 < L * T := by
    calc α * L ^ 2 = (α * L) * L := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < T * L := mul_lt_mul_of_pos_right w150875 w262360
      _ = L * T := mul_comm _ _
  have w251034 : α * T ^ 2 < L * T := by
    have w910092 : α * T < L := by
      apply w291411
      have w911673 : α ^ 6 * μ < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one₀ zero_le hα1.le)) hμ
      calc (α * T) ^ 7 = α ^ 6 * (α * T ^ 7) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ α ^ 6 * (μ * L ^ 7) := mul_le_mul_right hB _
        _ = (α ^ 6 * μ) * L ^ 7 := (mul_assoc _ _ _).symm
        _ < L ^ 7 := mul_lt_of_lt_one_left (pow_pos w262360 7) w911673
    calc α * T ^ 2 = (α * T) * T := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < L * T := mul_lt_mul_of_pos_right w910092 w404670
  have w277847 : α * J ^ 2 < L * T := by
    apply w291411
    have w283896 : (μ * L) ^ 7 < T ^ 7 := pow_lt_pow_left₀ hT zero_le (by norm_num)
    have h5 : α ^ 5 * μ ^ 2 ≤ μ ^ 7 := by
      calc α ^ 5 * μ ^ 2 ≤ μ ^ 5 * μ ^ 2 :=
            mul_le_mul_left (pow_le_pow_left₀ zero_le w232870 5) _
        _ = μ ^ 7 := (pow_add _ _ _).symm
    calc (α * J ^ 2) ^ 7 = α ^ 5 * (α * J ^ 7) ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ α ^ 5 * (μ * L ^ 7) ^ 2 := mul_le_mul_right (pow_le_pow_left₀ zero_le w513829 2) _
      _ = (α ^ 5 * μ ^ 2) * L ^ 14 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ μ ^ 7 * L ^ 14 := mul_le_mul_left h5 _
      _ = (μ * L) ^ 7 * L ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < T ^ 7 * L ^ 7 := mul_lt_mul_of_pos_right w283896 (pow_pos w262360 7)
      _ = (L * T) ^ 7 := by rw [mul_pow, mul_comm]
  have mono : ∀ y, x ≤ y → α * y ^ 2 < L * T → α * x ^ 2 < L * T := fun y hy h =>
    lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left₀ zero_le hy 2) _) h
  rcases hx with h | h | h
  · exact mono _ h w277847
  · exact mono _ h w251034
  · exact mono _ h w916902


theorem w217314 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hap : v090508 2 w δ) (hfr : w702175 w δ q)
    (s : Fin 4 → F) (w050337 : w439130.w559789.w897359 D s) (h2 : w 2 < 1) (w254759 : w (s 0) ≤ w (s 1))
      (h1 : w (s 1) < n746359 w s)
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s)
    (hT : w (s 1 / s 3) * w (lam D s) < w (v407895 D (s 0 / s 1)))
    (hB : w (s 0 / s 3) * w (v407895 D (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7)
    (w513829 : w (s 0 / s 3) * w (w403562 D δ (s 3 / s 1) (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7)
      :
    w (s 0 / s 3 * v674267 D δ q (s ∘ swap 0 2)) < w (lam D s) * w (v407895 D (s 0 / s 1)) := by
  have w713276 := w050337.ne
  set a := s 0 / s 3 with w112074
  set b := s 1 / s 3 with w749989
  have ha0 : a ≠ 0 := div_ne_zero (w713276 0) (w713276 3)
  have w055743 : b ≠ 0 := div_ne_zero (w713276 1) (w713276 3)
  have w605702 : lam D s = v407895 D b := rfl
  have hom : ∀ x : F, v407895 D (-x) = v407895 D x := fun x => by
    unfold v407895; rw [map_neg, neg_div_neg_eq]
  have w365541 : v674267 D δ q (s ∘ swap 0 2) = v489398 D δ q (-b) (-a) := by
    unfold v674267
    simp [Function.comp, Equiv.swap_apply_of_ne_of_ne, neg_div, w112074, w749989]
  have h3 : w (s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 (w713276 3)
  have w232870 : w a ≤ w b := by
    rw [w112074, w749989, map_div₀, map_div₀, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left w254759 _
  have hμ : w b < 1 := by
    rw [w749989, map_div₀, h3s]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le h1)).2 h1
  have hα0 : w a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
  have w735590 : 0 < w (v407895 D (s 0 / s 1)) := lt_of_le_of_lt zero_le hT
  have hL : w (lam D s) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero] at hB
    have := le_antisymm hB zero_le
    rcases mul_eq_zero.1 this with h | h
    · exact hα0 h
    · exact w735590.ne' (pow_eq_zero_iff (by norm_num) |>.1 h)
  rw [w605702] at hL hT hB w513829 ⊢
  have hsq := fun x => @w674702 (w a) (w b) (w (v407895 D b)) (w (v407895 D (s 0 / s 1)))
    (w (w403562 D δ (s 3 / s 1) (s 0 / s 1))) x w232870 hμ hL hT hB w513829
  have w459547 : w (v407895 D a) ≤ w (v407895 D (s 0 / s 1)) ∨ w (v407895 D a) ≤ w (v407895 D b) :=
    le_max_iff.1 (w522074 D w s w050337 (h2s.trans h3s.symm)).1
  have hJ' : w (w403562 D δ (-b) (-a)) ≤ w (w403562 D δ (s 3 / s 1) (s 0 / s 1)) ∨
      w (w403562 D δ (-b) (-a)) ≤ w (v407895 D (s 0 / s 1)) ∨ w (w403562 D δ (-b) (-a)) ≤ w (v407895 D b) := by
    obtain ⟨hF, -⟩ := w020263 D w δ hap b a w055743 ha0
    have e1 : 1 / b = s 3 / s 1 := by rw [w749989, one_div_div]
    have e2 : a / b = s 0 / s 1 := by
      rw [w112074, w749989]; field_simp [w713276 1, w713276 3]
    rw [e1, e2] at hF
    have hs : w403562 D δ (-b) (-a) = (w403562 D δ (-b) (-a) + w403562 D δ (s 3 / s 1) (s 0 / s 1)) -
        w403562 D δ (s 3 / s 1) (s 0 / s 1) := by ring
    have hle : w (w403562 D δ (-b) (-a)) ≤ max (w (w403562 D δ (-b) (-a) + w403562 D δ (s 3 / s 1) (s 0 / s 1)))
        (w (w403562 D δ (s 3 / s 1) (s 0 / s 1))) :=
      calc w (w403562 D δ (-b) (-a)) = w ((w403562 D δ (-b) (-a) + w403562 D δ (s 3 / s 1) (s 0 / s 1)) -
            w403562 D δ (s 3 / s 1) (s 0 / s 1)) := congrArg w hs
        _ ≤ _ := w.map_sub _ _
    rcases le_max_iff.1 hle with h | h
    · rcases le_max_iff.1 (h.trans hF) with h' | h'
      · right; right; exact h'
      · rcases w459547 with h'' | h''
        · right; left; exact h'.trans h''
        · right; right; exact h'.trans h''
    · left; exact h
  have hq : ∀ g : F, w (q g / g ^ 2) ≤ 1 := fun g => by
    rw [map_div₀, map_pow]; exact div_le_one_of_le₀ (hfr.bound g) zero_le
  rw [w365541]
  unfold v489398
  rw [hom, hom, mul_add, mul_add, mul_add]
  refine w.map_add_lt (w.map_add_lt (w.map_add_lt ?_ ?_) ?_) ?_
  · rw [map_mul, map_pow]; exact hsq _ hJ'
  · rw [map_mul, map_mul, map_pow]
    refine lt_of_le_of_lt (mul_le_mul_right (mul_le_of_le_one_left' (hq _)) _) ?_
    exact hsq _ (w459547.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h)))
  · rw [map_mul, map_mul, map_pow]
    refine lt_of_le_of_lt (mul_le_mul_right (mul_le_of_le_one_left' (hq _)) _) ?_
    exact hsq _ (Or.inr (Or.inr le_rfl))
  · rw [map_mul, map_mul]
    rcases w459547 with h | h
    · calc w a * (w (v407895 D b) * w (v407895 D a)) ≤ w a * (w (v407895 D b) * w (v407895 D (s 0 / s 1))) :=
            mul_le_mul_right (mul_le_mul_right h _) _
        _ < w (v407895 D b) * w (v407895 D (s 0 / s 1)) :=
            mul_lt_of_lt_one_left (mul_pos (zero_lt_iff.2 hL) w735590) (lt_of_le_of_lt w232870 hμ)
    · calc w a * (w (v407895 D b) * w (v407895 D a)) ≤ w a * w (v407895 D b) ^ 2 := by
            rw [sq]; exact mul_le_mul_right (mul_le_mul_right h _) _
        _ < w (v407895 D b) * w (v407895 D (s 0 / s 1)) := hsq _ (Or.inr (Or.inr le_rfl))

theorem w896751 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (w050337 : w439130.w559789.w897359 D s)
    (h2 : w 2 < 1) (w254759 : w (s 0) ≤ w (s 1)) (h1 : w (s 1) < n746359 w s)
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s)
    (hT : w (s 1 / s 3) * w (lam D s) < w (v407895 D (s 0 / s 1)))
    (w740289 : w (s 0 / s 3 * v674267 D δ q (s ∘ swap 0 2)) < w (lam D s) * w (v407895 D (s 0 / s 1))) :
    w (s 0 * v674267 D δ q (s ∘ swap 0 2) / s 2 ^ 2 + v407895 D (s 1 / s 3) * w868153 D s / s 2) =
      w (lam D s * v407895 D (s 0 / s 1) / s 2) := by
  have w713276 := w050337.ne
  have hN : n746359 w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 (w713276 3)
  have h32 : w (s 3 / s 2) = 1 := by
    rw [map_div₀, h2s, h3s, div_self hN]
  have hμ : w (s 1 / s 3) < 1 := by
    rw [map_div₀, h3s]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le' h1)).2 h1
  have w232870 : w (s 0 / s 3) ≤ w (s 1 / s 3) := by
    rw [map_div₀, map_div₀]; exact div_le_div_of_nonneg_right w254759 zero_le'
  have hα : w (s 0 / s 3) < 1 := lt_of_le_of_lt w232870 hμ
  have w337249 : 0 < w (v407895 D (s 0 / s 1)) := lt_of_le_of_lt zero_le' hT
  obtain ⟨hB1, w347809⟩ := w522074 D w s w050337 (h2s.trans h3s.symm)
  have w910092 : w (s 0 / s 3) * w (v407895 D (s 0 / s 3)) < w (v407895 D (s 0 / s 1)) := by
    rcases max_choice (w (v407895 D (s 0 / s 1))) (w (v407895 D (s 1 / s 3))) with hm | hm
    · rw [hm] at hB1
      exact lt_of_le_of_lt (mul_le_mul' le_rfl hB1) (mul_lt_of_lt_one_left w337249 hα)
    · rw [hm] at hB1
      calc w (s 0 / s 3) * w (v407895 D (s 0 / s 3)) ≤ w (s 1 / s 3) * w (v407895 D (s 1 / s 3)) :=
            mul_le_mul' w232870 hB1
        _ < _ := hT
  have h23 : w (v407895 D (s 2 / s 3)) < w (v407895 D (s 0 / s 1)) :=
    lt_of_le_of_lt w347809 (max_lt w910092 hT)
  have w152636 : w (w868153 D s) = w (v407895 D (s 0 / s 1)) := by
    unfold w868153; exact Valuation.map_add_eq_of_lt_left _ h23
  have hB : w (v407895 D (s 1 / s 3) * w868153 D s / s 2) = w (lam D s * v407895 D (s 0 / s 1) / s 2) := by
    simp only [map_mul, map_div₀, w152636]; rfl
  have hA : w (s 0 * v674267 D δ q (s ∘ swap 0 2) / s 2 ^ 2) <
      w (lam D s * v407895 D (s 0 / s 1) / s 2) := by
    have he1 : s 0 * v674267 D δ q (s ∘ swap 0 2) / s 2 ^ 2 =
        s 0 / s 3 * v674267 D δ q (s ∘ swap 0 2) * (s 3 / s 2) / s 2 := by
      field_simp [w713276 2, w713276 3]
    have w344415 : 0 < w (s 2) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (w713276 2))
    have hl : w (s 0 * v674267 D δ q (s ∘ swap 0 2) / s 2 ^ 2) =
        w (s 0 / s 3 * v674267 D δ q (s ∘ swap 0 2)) / w (s 2) := by
      rw [he1, map_div₀, map_mul, h32, mul_one]
    have hr : w (lam D s * v407895 D (s 0 / s 1) / s 2) =
        w (lam D s) * w (v407895 D (s 0 / s 1)) / w (s 2) := by
      rw [map_div₀, map_mul]
    rw [hl, hr, div_lt_div_iff_of_pos_right w344415]
    exact w740289
  rw [Valuation.map_add_eq_of_lt_right _ (hB ▸ hA), hB]

theorem w294133 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (s : Fin 4 → F)
    (h0 : w (s 0) < w (s 2)) (w918091 : w (s 0) < w (s 3)) (hnc : ¬ w (s 0 + s 1) < w (s 1)) :
    ∀ i, ¬ w623087 D w (w694462 i s) := by
  intro i hN
  obtain ⟨-, h, -⟩ := hN
  fin_cases i
  · exact hnc (by simpa [w694462] using h)
  · have h' : w (s 0 + s 2) < w (s 2) := by simpa [w694462, Equiv.swap_apply_of_ne_of_ne] using h
    rw [Valuation.map_add_eq_of_lt_right _ h0] at h'; exact lt_irrefl _ h'
  · have h' : w (s 0 + s 3) < w (s 3) := by simpa [w694462, Equiv.swap_apply_of_ne_of_ne] using h
    rw [Valuation.map_add_eq_of_lt_right _ w918091] at h'; exact lt_irrefl _ h'

theorem w808012 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (w050337 : w439130.w559789.w897359 D s) (h2 : w 2 < 1)
    (w254759 : w (s 0) ≤ w (s 1)) (h1 : w (s 1) < n746359 w s)
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s)
    (hnc : ¬ w (s 0 + s 1) < w (s 1)) (hT : w (s 1 / s 3) * w (lam D s) < w (v407895 D (s 0 / s 1)))
    (w740289 : w (s 0 / s 3 * v674267 D δ q (s ∘ swap 0 2)) < w (lam D s) * w (v407895 D (s 0 / s 1)))
    (hq : ∀ E, w293445 D w δ q s E → v885041 w s E ≤ w 2 ^ 49 * w439130.w559789.w492462 D w δ s)
    (w181890 : w439130.w559789.w492462 D w δ s = (v081207 w s * w439130.w559789.f670928 D w s) ^ 14) (w890153 : v081207 w s = w (s 1 / s 3))
    (hep : w439130.w559789.f670928 D w s = w (s 1 / s 3) * w (lam D s) ^ 7) :
    w (s 0 / s 1 * w563421 D s ^ 7) ≤ w 2 ^ 7 * w (s 1 / s 3) ^ 4 / w (s 1 / s 3) ^ 3 := by
  have w713276 := w050337.ne
  by_cases hL : lam D s = 0
  · have : w563421 D s = 0 := by unfold w563421; rw [hL, div_zero]
    rw [this]; simp
  have hN : n746359 w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 (w713276 3)
  have w291740 : 0 < n746359 w s := zero_lt_iff.2 hN
  have hlt : w (s 0) < n746359 w s :=
    lt_of_le_of_lt w254759 h1
  have hE : w293445 D w δ q s (s 0 * v674267 D δ q (s ∘ swap 0 2) / s 2 ^ 2 +
      v407895 D (s 1 / s 3) * w868153 D s / s 2) :=
    Or.inr ⟨w294133 D w s (h2s ▸ hlt) (h3s ▸ hlt) hnc,
      Or.inr ⟨hlt, h2s, h3s, rfl⟩⟩
  have w105981 := w896751 D w δ q s w050337 h2 w254759 h1 h2s h3s hT w740289
  have w247376 := hq _ hE
  rw [w181890, w890153, hep] at w247376
  unfold v885041 at w247376
  have h32 : w (s 3 / s 2) = 1 := by
    rw [map_div₀, h2s, h3s, div_self hN]
  have hP : w ((∏ i, s i) ^ 2 * (s 0 * v674267 D δ q (s ∘ swap 0 2) / s 2 ^ 2 +
      v407895 D (s 1 / s 3) * w868153 D s / s 2) ^ 7 / s 0) =
      w (s 0 / s 1 * w563421 D s ^ 7) * w ((s 1 / s 3) ^ 3 * lam D s ^ 14) := by
    have e1 : w ((∏ i, s i) ^ 2 * (s 0 * v674267 D δ q (s ∘ swap 0 2) / s 2 ^ 2 +
        v407895 D (s 1 / s 3) * w868153 D s / s 2) ^ 7 / s 0) =
        w ((∏ i, s i) ^ 2 * (lam D s * v407895 D (s 0 / s 1) / s 2) ^ 7 / s 0) := by
      simp only [map_mul, map_div₀, map_pow, w105981]
    have e2 : (∏ i, s i) ^ 2 * (lam D s * v407895 D (s 0 / s 1) / s 2) ^ 7 / s 0 =
        s 0 / s 1 * w563421 D s ^ 7 * ((s 1 / s 3) ^ 3 * lam D s ^ 14) * (s 3 / s 2) ^ 5 := by
      unfold w563421
      rw [Fin.prod_univ_four]
      field_simp [w713276 0, w713276 1, w713276 2, w713276 3, hL]
    rw [e1, e2, map_mul, map_pow, h32, one_pow, mul_one, map_mul]
  have hR : w 2 ^ 49 * (w (s 1 / s 3) * (w (s 1 / s 3) * w (lam D s) ^ 7)) ^ 14 =
      (w (2 ^ 7 * (s 1 / s 3) ^ 4 / (s 1 / s 3) ^ 3) * w ((s 1 / s 3) ^ 3 * lam D s ^ 14)) ^ 7 := by
    simp only [← map_pow, ← map_mul]
    congr 1
    field_simp [w713276 1, w713276 3]
  rw [hP, hR] at w247376
  have hc : 0 < w ((s 1 / s 3) ^ 3 * lam D s ^ 14) := by
    refine zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ?_)
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero (w713276 1) (w713276 3))) (pow_ne_zero _ hL)
  have h7 := le_of_pow_le_pow_left₀ (by norm_num) zero_le' w247376
  have w376869 := le_of_mul_le_mul_right h7 hc
  simpa only [map_mul, map_div₀, map_pow] using w376869

theorem w419826 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hap : v090508 2 w δ) (hfr : w702175 w δ q)
    (s : Fin 4 → F) (w050337 : w439130.w559789.w897359 D s) (h2 : w 2 < 1) (w254759 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s) (hcan : w (s 0 + s 1) < w (s 1)) :
    w (s 1 / s 3) * w (lam D s) * w (v407895 D (s 0 / s 1)) ≤ max (w (w057948 D δ q s))
      (w ((s 0 + s 1) / s 3) ^ 2 *
      max (max (w (w403562 D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2) (w (v407895 D ((s 0 + s 1) / s 3)) ^ 2))
        (max (w (lam D s) ^ 2) (w (lam D s) * w (v407895 D ((s 0 + s 1) / s 3))))) := by
  have hs0 := w050337.ne 0
  have hs1 := w050337.ne 1
  have w874173 := w050337.ne 3
  have w798896 : s 0 + s 1 ≠ 0 := w050337.off 0 1 (by decide)
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by
    have := w050337.eq; rw [Fin.sum_univ_four] at this; exact this
  have hc0 : s 1 / s 3 ≠ 0 := div_ne_zero hs1 w874173
  have w055743 : (s 0 + s 1) / s 3 ≠ 0 := div_ne_zero w798896 w874173
  have hx1 : s 0 / s 1 + 1 ≠ 0 := by
    rw [div_add_one hs1]; exact div_ne_zero w798896 hs1
  have w466022 : (s 0 + s 1) / s 3 = s 1 / s 3 * (s 0 / s 1 + 1) := by
    field_simp
  have hU : -s 1 / s 3 = -(s 1 / s 3) := neg_div _ _
  have w190741 : v407895 D (-s 1 / s 3) = lam D s := by
    unfold lam v407895; rw [hU, map_neg, neg_div_neg_eq]
  have w826361 : D ((s 0 + s 1) / s 3) =
      s 1 / s 3 * D (s 0 / s 1) + (s 0 / s 1 + 1) * D (s 1 / s 3) := by
    rw [w466022, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, Derivation.map_one_eq_zero,
      add_zero]
  have hY : (s 0 + s 1) / s 3 * v407895 D (-s 1 / s 3) *
      (v407895 D ((s 0 + s 1) / s 3) - v407895 D (-s 1 / s 3)) = lam D s * (s 1 / s 3) * D (s 0 / s 1) := by
    have key : ∀ c x e f : F, c ≠ 0 → x + 1 ≠ 0 →
        c * (x + 1) * (e / c) * ((c * f + (x + 1) * e) / (c * (x + 1)) - e / c) =
          e / c * c * f := by
      intro c x e f hc hx; field_simp; ring
    rw [w190741]; unfold lam v407895; rw [w826361, w466022]
    exact key _ _ _ _ hc0 hx1
  have w847864 : 1 + (s 0 + s 1) / s 3 = -(s 2 / s 3) := by
    field_simp
    linear_combination hsum
  have hnA : n746359 w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 w874173
  have w281255 : w (1 + (s 0 + s 1) / s 3) = 1 := by
    rw [w847864, Valuation.map_neg, map_div₀, h2s, h3s, div_self hnA]
  have h1b : 1 + (s 0 + s 1) / s 3 ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at w281255; exact zero_ne_one w281255
  have hH : w057948 D δ q s * (1 + (s 0 + s 1) / s 3) ^ 2 =
      ((s 0 + s 1) / s 3) ^ 2 * v489398 D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3) +
        lam D s * (s 1 / s 3) * D (s 0 / s 1) := by
    rw [← hY]; unfold w057948; dsimp only; exact div_mul_cancel₀ _ (pow_ne_zero 2 h1b)
  have hw01 : w (s 0) = w (s 1) := by
    by_contra w713276
    exact absurd (w.map_add_eq_of_lt_right (lt_of_le_of_ne w254759 w713276)) (ne_of_lt hcan)
  have hwx : w (s 0 / s 1) = 1 := by
    rw [map_div₀, hw01, div_self ((Valuation.ne_zero_iff _).2 hs1)]
  have w252782 : D (s 0 / s 1) = s 0 / s 1 * v407895 D (s 0 / s 1) := by
    unfold v407895; rw [mul_div_cancel₀ _ (div_ne_zero hs0 hs1)]
  have w381114 : w (lam D s * (s 1 / s 3) * D (s 0 / s 1)) =
      w (s 1 / s 3) * w (lam D s) * w (v407895 D (s 0 / s 1)) := by
    rw [w252782, map_mul, map_mul, map_mul, hwx, one_mul, mul_comm (w (lam D s))]
  have w036682 : w (lam D s * (s 1 / s 3) * D (s 0 / s 1)) ≤ max (w (w057948 D δ q s))
      (w (((s 0 + s 1) / s 3) ^ 2 * v489398 D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3))) := by
    have e : lam D s * (s 1 / s 3) * D (s 0 / s 1) = w057948 D δ q s * (1 + (s 0 + s 1) / s 3) ^ 2 -
        ((s 0 + s 1) / s 3) ^ 2 * v489398 D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3) := by
      rw [hH]; ring
    rw [e]
    refine (Valuation.map_sub w _ _).trans (max_le_max (le_of_eq ?_) le_rfl)
    rw [map_mul, map_pow, w281255, one_pow, mul_one]
  have w094685 : ∀ g : F, g ≠ 0 → w (q g / g ^ 2) ≤ 1 := by
    intro g hg; rw [map_div₀, map_pow]; exact div_le_one_of_le₀ (hfr.bound g) zero_le'
  have hj : w (w403562 D δ (-(s 1 / s 3)) ((s 0 + s 1) / s 3)) ≤
      max (w (w403562 D δ (s 1 / s 3) ((s 0 + s 1) / s 3))) (w (v407895 D ((s 0 + s 1) / s 3))) := by
    have h := (w020263 D w δ hap (s 1 / s 3) ((s 0 + s 1) / s 3) hc0 w055743).2
    rw [← sub_add_cancel (w403562 D δ (-(s 1 / s 3)) ((s 0 + s 1) / s 3))
      (w403562 D δ (s 1 / s 3) ((s 0 + s 1) / s 3))]
    exact (Valuation.map_add w _ _).trans
      (max_le (h.trans (le_max_right _ _)) (le_max_left _ _))
  have w365541 : w (v489398 D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3)) ≤
      max (max (w (w403562 D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2)
        (w (v407895 D ((s 0 + s 1) / s 3)) ^ 2))
        (max (w (lam D s) ^ 2) (w (lam D s) * w (v407895 D ((s 0 + s 1) / s 3)))) := by
    unfold v489398
    rw [w190741, hU]
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
    · rw [map_pow]
      refine le_max_of_le_left ?_
      rcases le_total (w (w403562 D δ (s 1 / s 3) ((s 0 + s 1) / s 3)))
        (w (v407895 D ((s 0 + s 1) / s 3))) with h | h
      · rw [max_eq_right h] at hj
        exact le_max_of_le_right (pow_le_pow_left₀ zero_le' hj 2)
      · rw [max_eq_left h] at hj
        exact le_max_of_le_left (pow_le_pow_left₀ zero_le' hj 2)
    · rw [map_mul, map_pow]
      refine le_max_of_le_left (le_max_of_le_right ?_)
      calc _ ≤ 1 * w (v407895 D ((s 0 + s 1) / s 3)) ^ 2 :=
            mul_le_mul' (w094685 _ (neg_ne_zero.2 hc0)) le_rfl
        _ = _ := one_mul _
    · rw [map_mul, map_pow]
      refine le_max_of_le_right (le_max_of_le_left ?_)
      calc _ ≤ 1 * w (lam D s) ^ 2 := mul_le_mul' (w094685 _ w055743) le_rfl
        _ = _ := one_mul _
    · rw [map_mul]
      exact le_max_of_le_right (le_max_right _ _)
  rw [← w381114]
  refine w036682.trans (max_le_max le_rfl ?_)
  rw [map_mul, map_pow]
  exact mul_le_mul' le_rfl w365541

theorem w644710 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (w050337 : w439130.w559789.w897359 D s) (h2 : w 2 < 1) (w254759 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s) (hcan : w (s 0 + s 1) < w (s 1)) :
    w (D ((s 0 + s 1) / s 3)) ≤ max (w (s 1 / s 3) * w (v407895 D (s 0 / s 1)))
      (w ((s 0 + s 1) / s 3) * w (lam D s)) := by
  have w713276 := w050337.ne
  have hx : s 1 / s 3 ≠ 0 := div_ne_zero (w713276 1) (w713276 3)
  have hr : s 0 / s 1 ≠ 0 := div_ne_zero (w713276 0) (w713276 1)
  have hb : (s 0 + s 1) / s 3 = s 1 / s 3 * (s 0 / s 1 + 1) := by
    field_simp [w713276 1, w713276 3]
  have w252782 : D (s 1 / s 3) = s 1 / s 3 * lam D s := by
    unfold lam v407895; rw [mul_div_assoc', eq_div_iff hx, mul_comm]
  have w378662 : D (s 0 / s 1) = s 0 / s 1 * v407895 D (s 0 / s 1) := by
    unfold v407895; rw [mul_div_assoc', eq_div_iff hr, mul_comm]
  have w826361 : D ((s 0 + s 1) / s 3) =
      (s 0 + s 1) / s 3 * lam D s + s 1 / s 3 * (s 0 / s 1 * v407895 D (s 0 / s 1)) := by
    rw [hb, Derivation.leibniz, map_add, Derivation.map_one_eq_zero, add_zero, smul_eq_mul,
      smul_eq_mul, w252782, ← w378662]
    ring
  have hr1 : w (s 0 / s 1) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ w254759 zero_le
  rw [w826361]
  refine le_trans (w.map_add _ _) (max_le ?_ ?_)
  · exact le_max_of_le_right (by rw [map_mul])
  · apply le_max_of_le_left
    rw [map_mul, map_mul]
    calc w (s 1 / s 3) * (w (s 0 / s 1) * w (v407895 D (s 0 / s 1)))
        ≤ w (s 1 / s 3) * (1 * w (v407895 D (s 0 / s 1))) :=
          mul_le_mul' le_rfl (mul_le_mul' hr1 le_rfl)
      _ = w (s 1 / s 3) * w (v407895 D (s 0 / s 1)) := by rw [one_mul]

theorem w237788 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (w050337 : w439130.w559789.w897359 D s) (h2 : w 2 < 1)
    (w254759 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s)
    (hcan : w (s 0 + s 1) < w (s 1)) (hnn : w439130.w559789.o153732 D w s < w439130.w559789.f670928 D w s)
    (w181890 : w439130.w559789.w492462 D w δ s = (v081207 w s * w439130.w559789.f670928 D w s) ^ 6 * w439130.w559789.w541482 D w δ s ^ 8)
    (hlast : ((w (s 0 + s 1) / n746359 w s) ^ 7 * w439130.w559789.f670928 D w s ^ 2 / v081207 w s ^ 5) ^ 7 < w439130.w559789.w492462 D w δ s)
    (hq : ∀ E, w293445 D w δ q s E → v885041 w s E ≤ w 2 ^ 49 * w439130.w559789.w492462 D w δ s)
    (w890153 : v081207 w s = w (s 1 / s 3)) (hep : w439130.w559789.f670928 D w s = w (s 1 / s 3) * w (lam D s) ^ 7)
      (hL : w (lam D s) ≠ 0) (Θ : Γ)
    (hΘ : w (s 1 * w793085 D δ s / lam D s) ^ 2 = Θ * w (s 1 / s 3)) :
    w (w057948 D δ q s) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * w (s 1 / s 3) ^ 4 * w (lam D s) ^ 14 ∧
      w ((s 0 + s 1) / s 3) ^ 7 < Θ ^ 4 * w (s 1 / s 3) ^ 3 := by
  have w713276 := w050337.ne
  have hA : n746359 w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 (w713276 3)
  have hμ : w (s 1 / s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 (div_ne_zero (w713276 1) (w713276 3))
  have hw1 : w (s 1) = w (s 1 / s 3) * n746359 w s := by
    rw [map_div₀, h3s, div_mul_cancel₀ _ hA]
  have hw0 : w (s 0) = w (s 1) := by
    have e : s 0 = (s 0 + s 1) + -s 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right, Valuation.map_neg]
    rwa [Valuation.map_neg]
  have h13 : w (s 1) ≤ w (s 3) :=
    by rw [h3s]; exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have w752278 : w623087 D w s := ⟨hnn, hcan, lt_of_lt_of_le hcan h13⟩
  have hjs : w439130.w559789.w541482 D w δ s = w (s 1 / s 3) ^ 2 * n746359 w s ^ 7 * w (w793085 D δ s) ^ 7 := by
    unfold w439130.w559789.w541482
    rw [if_pos w752278, Fin.prod_univ_four, map_mul, map_pow, map_mul, map_mul, map_mul, hw0, hw1,
      h2s, h3s]
    field_simp
  have key : w (s 1 / s 3) * n746359 w s ^ 2 * w (w793085 D δ s) ^ 2 = Θ * w (lam D s) ^ 2 := by
    rw [map_div₀, map_mul, hw1] at hΘ
    calc w (s 1 / s 3) * n746359 w s ^ 2 * w (w793085 D δ s) ^ 2
        = (w (s 1 / s 3) * n746359 w s * w (w793085 D δ s) / w (lam D s)) ^ 2 / w (s 1 / s 3) *
            w (lam D s) ^ 2 := by field_simp
      _ = Θ * w (s 1 / s 3) / w (s 1 / s 3) * w (lam D s) ^ 2 := by rw [hΘ]
      _ = Θ * w (lam D s) ^ 2 := by field_simp
  have w592610 : w439130.w559789.w492462 D w δ s = Θ ^ 28 * w (lam D s) ^ 98 := by
    rw [w181890, w890153, hep, hjs]
    calc (w (s 1 / s 3) * (w (s 1 / s 3) * w (lam D s) ^ 7)) ^ 6 *
          (w (s 1 / s 3) ^ 2 * n746359 w s ^ 7 * w (w793085 D δ s) ^ 7) ^ 8
        = (w (s 1 / s 3) * n746359 w s ^ 2 * w (w793085 D δ s) ^ 2) ^ 28 * w (lam D s) ^ 42 := by
          field_simp
      _ = (Θ * w (lam D s) ^ 2) ^ 28 * w (lam D s) ^ 42 := by rw [key]
      _ = Θ ^ 28 * w (lam D s) ^ 98 := by field_simp
  have hμ0 : 0 < w (s 1 / s 3) := zero_lt_iff.2 hμ
  constructor
  · have hE := hq (w057948 D δ q s / s 0) (Or.inl ⟨w752278, rfl⟩)
    have w247376 : v885041 w s (w057948 D δ q s / s 0) = (w (w057948 D δ q s) ^ 7 / w (s 1 / s 3) ^ 4) ^ 7 := by
      unfold v885041
      rw [Fin.prod_univ_four, map_div₀, map_mul, map_pow, map_pow, map_div₀, map_mul, map_mul,
        map_mul, hw0, hw1, h2s, h3s]
      field_simp
    rw [w247376, w592610] at hE
    have w745764 : (w (w057948 D δ q s) ^ 7 / w (s 1 / s 3) ^ 4) ^ 7 ≤
        (w 2 ^ 7 * Θ ^ 4 * w (lam D s) ^ 14) ^ 7 := by
      refine le_of_le_of_eq hE ?_
      field_simp
    have h7 := (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).1 w745764
    rw [div_le_iff₀ (pow_pos hμ0 4)] at h7
    refine le_of_le_of_eq h7 ?_
    field_simp
  · rw [w890153, hep, w592610] at hlast
    have hβ : w ((s 0 + s 1) / s 3) = w (s 0 + s 1) / n746359 w s := by rw [map_div₀, h3s]
    have hl' : (w ((s 0 + s 1) / s 3) ^ 7 / w (s 1 / s 3) ^ 3 * w (lam D s) ^ 14) ^ 7 <
        (Θ ^ 4 * w (lam D s) ^ 14) ^ 7 := by
      rw [hβ]
      refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq hlast ?_)
      · field_simp
      · field_simp
    have h7 := lt_of_pow_lt_pow_left₀ 7 zero_le' hl'
    have w376869 := lt_of_mul_lt_mul_right' h7
    rwa [div_lt_iff₀ (pow_pos hμ0 3)] at w376869

theorem w735832 (μ L T β J O H Θ c : Γ) (hμ0 : μ ≠ 0) (hμ1 : μ ≤ 1)
    (w262360 : L ≠ 0) (w762939 : T < L)
    (hI : μ * L * T ≤ max H (β ^ 2 * max (max (J ^ 2) (O ^ 2)) (max (L ^ 2) (L * O))))
    (w513829 : β * O ≤ max (μ * T) (β * L)) (hK : H ^ 7 ≤ c ^ 7 * Θ ^ 4 * μ ^ 4 * L ^ 14)
    (hβ : β ^ 7 < Θ ^ 4 * μ ^ 3) (hΘ : β ^ 2 * J ^ 2 = Θ * μ * L ^ 2) (w356068 : Θ ≤ μ) :
    T ^ 7 ≤ max (c ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7) * L ^ 7 := by
  have hμp : 0 < μ := zero_lt_iff.2 hμ0
  have hLp : 0 < L := zero_lt_iff.2 w262360
  have hA : μ * T ≤ β ^ 2 * L → T ^ 7 ≤ max (c ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7) * L ^ 7 := by
    intro h
    have h1 : (μ * T) ^ 7 ≤ (β ^ 2 * L) ^ 7 := pow_le_pow_left₀ zero_le' h 7
    have h2 : (β ^ 7) ^ 2 ≤ (Θ ^ 4 * μ ^ 3) ^ 2 := pow_le_pow_left₀ zero_le' hβ.le 2
    have h3 : Θ ^ 8 * μ ^ 6 ≤ Θ ^ 7 * μ ^ 7 := by
      have := mul_le_mul_right w356068 (Θ ^ 7 * μ ^ 6)
      rw [pow_succ Θ 7, pow_succ μ 6]
      calc Θ ^ 7 * Θ * μ ^ 6 = Θ ^ 7 * μ ^ 6 * Θ := mul_right_comm _ _ _
        _ ≤ Θ ^ 7 * μ ^ 6 * μ := this
        _ = Θ ^ 7 * (μ ^ 6 * μ) := mul_assoc _ _ _
    have h4 : μ ^ 7 * T ^ 7 ≤ μ ^ 7 * (Θ ^ 7 * L ^ 7) := by
      calc μ ^ 7 * T ^ 7 = (μ * T) ^ 7 := (mul_pow _ _ _).symm
        _ ≤ (β ^ 2 * L) ^ 7 := h1
        _ = (β ^ 7) ^ 2 * L ^ 7 := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ (Θ ^ 4 * μ ^ 3) ^ 2 * L ^ 7 := mul_le_mul_left h2 _
        _ = Θ ^ 8 * μ ^ 6 * L ^ 7 := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ Θ ^ 7 * μ ^ 7 * L ^ 7 := mul_le_mul_left h3 _
        _ = μ ^ 7 * (Θ ^ 7 * L ^ 7) := by rw [mul_comm (Θ ^ 7), mul_assoc]
    have h5 := (mul_le_mul_iff_right₀ (pow_pos hμp 7)).1 h4
    exact h5.trans (mul_le_mul_left (le_max_right _ _) _)
  have hL2 : μ * L * T ≤ β ^ 2 * L ^ 2 →
      T ^ 7 ≤ max (c ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7) * L ^ 7 := by
    intro h
    apply hA
    apply (mul_le_mul_iff_right₀ hLp).1
    calc L * (μ * T) = μ * L * T := by ac_rfl
      _ ≤ β ^ 2 * L ^ 2 := h
      _ = L * (β ^ 2 * L) := by rw [pow_two L]; ac_rfl
  have w195375 : β < 1 := by
    have h7 : β ^ 7 < 1 := by
      calc β ^ 7 < Θ ^ 4 * μ ^ 3 := hβ
        _ ≤ 1 * 1 := mul_le_mul' (pow_le_one₀ zero_le' (w356068.trans hμ1))
            (pow_le_one₀ zero_le' hμ1)
        _ = 1 := one_mul 1
    by_contra hc
    exact absurd (one_le_pow₀ (not_lt.1 hc) : 1 ≤ β ^ 7) (not_le.2 h7)
  rcases eq_or_ne T 0 with hT | hT
  · rw [hT, zero_pow (by norm_num)]
    exact zero_le'
  have w337249 : 0 < T := zero_lt_iff.2 hT
  rcases le_max_iff.1 hI with hH | hM
  · refine le_trans ?_ (mul_le_mul_left (le_max_left _ _) _)
    have h1 : (μ * L * T) ^ 7 ≤ c ^ 7 * Θ ^ 4 * μ ^ 4 * L ^ 14 :=
      (pow_le_pow_left₀ zero_le' hH 7).trans hK
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hμp 3)]
    apply (mul_le_mul_iff_left₀ (mul_pos (pow_pos hμp 4) (pow_pos hLp 7))).1
    calc T ^ 7 * μ ^ 3 * (μ ^ 4 * L ^ 7) = (μ * L * T) ^ 7 := by
          rw [mul_pow, mul_pow, show μ ^ 7 = μ ^ 3 * μ ^ 4 by rw [← pow_add]]
          simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ c ^ 7 * Θ ^ 4 * μ ^ 4 * L ^ 14 := h1
      _ = c ^ 7 * Θ ^ 4 * L ^ 7 * (μ ^ 4 * L ^ 7) := by
          rw [show L ^ 14 = L ^ 7 * L ^ 7 by rw [← pow_add]]
          ac_rfl
  rcases max_choice (max (J ^ 2) (O ^ 2)) (max (L ^ 2) (L * O)) with h | h <;> rw [h] at hM
  · rcases max_choice (J ^ 2) (O ^ 2) with h' | h' <;> rw [h'] at hM
    · rw [hΘ] at hM
      have h1 : μ * L * T ≤ μ * L * (Θ * L) := by
        calc μ * L * T ≤ Θ * μ * L ^ 2 := hM
          _ = μ * L * (Θ * L) := by rw [pow_two]; ac_rfl
      have hT' := (mul_le_mul_iff_right₀ (mul_pos hμp hLp)).1 h1
      calc T ^ 7 ≤ (Θ * L) ^ 7 := pow_le_pow_left₀ zero_le' hT' 7
        _ = Θ ^ 7 * L ^ 7 := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_left (le_max_right _ _) _
    · rcases le_max_iff.1 w513829 with hO | hO
      · exfalso
        have h1 : μ * T * L ≤ μ * T * (μ * T) := by
          calc μ * T * L = μ * L * T := mul_right_comm _ _ _
            _ ≤ β ^ 2 * O ^ 2 := hM
            _ = (β * O) ^ 2 := (mul_pow _ _ _).symm
            _ ≤ (μ * T) ^ 2 := pow_le_pow_left₀ zero_le' hO 2
            _ = μ * T * (μ * T) := pow_two _
        have h2 := (mul_le_mul_iff_right₀ (mul_pos hμp w337249)).1 h1
        have h3 : μ * T ≤ T := mul_le_of_le_one_left' hμ1
        exact lt_irrefl L ((h2.trans h3).trans_lt w762939)
      · apply hL2
        calc μ * L * T ≤ β ^ 2 * O ^ 2 := hM
          _ = (β * O) ^ 2 := (mul_pow _ _ _).symm
          _ ≤ (β * L) ^ 2 := pow_le_pow_left₀ zero_le' hO 2
          _ = β ^ 2 * L ^ 2 := mul_pow _ _ _
  · rcases max_choice (L ^ 2) (L * O) with h' | h' <;> rw [h'] at hM
    · exact hL2 hM
    · have w217731 : μ * T ≤ β * (β * O) := by
        apply (mul_le_mul_iff_right₀ hLp).1
        calc L * (μ * T) = μ * L * T := by ac_rfl
          _ ≤ β ^ 2 * (L * O) := hM
          _ = L * (β * (β * O)) := by rw [pow_two]; ac_rfl
      rcases le_max_iff.1 w513829 with hO | hO
      · exfalso
        have h1 : μ * T ≤ β * (μ * T) := w217731.trans (mul_le_mul_right hO β)
        have h2 : β * (μ * T) < μ * T := mul_lt_of_lt_one_left (mul_pos hμp w337249) w195375
        exact lt_irrefl _ (h1.trans_lt h2)
      · apply hA
        calc μ * T ≤ β * (β * O) := w217731
          _ ≤ β * (β * L) := mul_le_mul_right hO β
          _ = β ^ 2 * L := by rw [pow_two, mul_assoc]

theorem w324278 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (w050337 : w439130.w559789.w897359 D s) (h2 : w 2 < 1)
    (w254759 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s)
    (hcan : w (s 0 + s 1) < w (s 1)) (hL : w (lam D s) ≠ 0)
    (hT : w (v407895 D (s 0 / s 1)) < w (lam D s))
    (hI : w (s 1 / s 3) * w (lam D s) * w (v407895 D (s 0 / s 1)) ≤ max (w (w057948 D δ q s))
      (w ((s 0 + s 1) / s 3) ^ 2 *
      max (max (w (w403562 D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2) (w (v407895 D ((s 0 + s 1) / s 3)) ^ 2))
        (max (w (lam D s) ^ 2) (w (lam D s) * w (v407895 D ((s 0 + s 1) / s 3))))))
    (w513829 : w (D ((s 0 + s 1) / s 3)) ≤ max (w (s 1 / s 3) * w (v407895 D (s 0 / s 1)))
      (w ((s 0 + s 1) / s 3) * w (lam D s))) (Θ : Γ)
    (hK : w (w057948 D δ q s) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * w (s 1 / s 3) ^ 4 * w (lam D s) ^ 14)
    (hβ : w ((s 0 + s 1) / s 3) ^ 7 < Θ ^ 4 * w (s 1 / s 3) ^ 3)
    (hΘ : w (s 1 * w793085 D δ s / lam D s) ^ 2 = Θ * w (s 1 / s 3)) (w356068 : Θ ≤ w (s 1 / s 3)) :
    w (s 0 / s 1 * w563421 D s ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (s 1 / s 3) ^ 3) (Θ ^ 7) := by
  have w713276 := w050337.ne
  have hw : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (w713276 i)
  have hs1 : s 1 ≠ 0 := w713276 1
  have w874173 : s 3 ≠ 0 := w713276 3
  have w605702 : lam D s ≠ 0 := (Valuation.ne_zero_iff w).1 hL
  have hs0 : w (s 0) = w (s 1) := by
    apply le_antisymm w254759
    have e : s 1 = (s 0 + s 1) - s 0 := by ring
    have hm : w (s 1) ≤ max (w (s 0 + s 1)) (w (s 0)) := by
      rw [e]
      conv_rhs => rw [← e]
      exact Valuation.map_sub _ _ _
    rcases le_max_iff.1 hm with h | h
    · exact absurd h (not_le.2 hcan)
    · exact h
  have hμ0 : w (s 1 / s 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero hs1 w874173)
  have hμ1 : w (s 1 / s 3) ≤ 1 := by
    have hA : 0 < n746359 w s := by rw [← h3s]; exact zero_lt_iff.2 (hw 3)
    rw [map_div₀, h3s, div_le_iff₀ hA, one_mul]
    exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have w762939 : w (v407895 D (s 0 / s 1)) < w (lam D s) := hT
  have hJ' : w ((s 0 + s 1) / s 3) * w (v407895 D ((s 0 + s 1) / s 3)) ≤
      max (w (s 1 / s 3) * w (v407895 D (s 0 / s 1))) (w ((s 0 + s 1) / s 3) * w (lam D s)) := by
    have hb : (s 0 + s 1) / s 3 ≠ 0 := div_ne_zero (w050337.off 0 1 (by decide)) w874173
    have e : (s 0 + s 1) / s 3 * v407895 D ((s 0 + s 1) / s 3) = D ((s 0 + s 1) / s 3) := by
      unfold v407895
      exact mul_div_cancel₀ _ hb
    rw [← map_mul, e]
    exact w513829
  have w755122 : w ((s 0 + s 1) / s 3) ^ 2 * w (w403562 D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2 =
      Θ * w (s 1 / s 3) * w (lam D s) ^ 2 := by
    have e : s 1 * w793085 D δ s / lam D s =
        (s 0 + s 1) / s 3 * w403562 D δ (s 1 / s 3) ((s 0 + s 1) / s 3) / lam D s := by
      unfold w793085
      field_simp
    rw [e, map_div₀, map_mul, div_pow, div_eq_iff (pow_ne_zero 2 hL), mul_pow] at hΘ
    exact hΘ
  have hgoal : w (s 0 / s 1 * w563421 D s ^ 7) = w (v407895 D (s 0 / s 1)) ^ 7 / w (lam D s) ^ 7 := by
    rw [map_mul, map_pow, map_div₀ w (s 0), hs0, div_self (hw 1), one_mul, w563421, map_div₀,
      div_pow]
  rw [hgoal, div_le_iff₀ (pow_pos (zero_lt_iff.2 hL) 7)]
  exact w735832 _ _ _ _ _ _ _ Θ (w 2) hμ0 hμ1 hL w762939 hI hJ' hK hβ w755122 w356068



theorem w946650 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (w050337 : w439130.w559789.w897359 D s) (h2 : w 2 < 1)
    (w254759 : w (s 0) ≤ w (s 1)) (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s)
    (hcan : w (s 0 + s 1) < w (s 1)) (hnn : w439130.w559789.o153732 D w s < v081207 w s ^ 2 * w439130.w559789.f670928 D w s) :
    w (v407895 D (s 0 / s 1)) < w (lam D s) := by
  have w713276 := w050337.ne
  obtain ⟨w890153, -, w791923, -⟩ := w618374 D w s w050337 h2 w254759 h2s h3s
  obtain ⟨hep, -, -⟩ := w144164 D w s w050337 h2 w254759 h2s h3s hnn
  have hw0 : w (s 0) = w (s 1) := by
    have e : s 0 = (s 0 + s 1) + -s 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right, Valuation.map_neg]
    rwa [Valuation.map_neg]
  have hα : w (s 0 / s 3) = w (s 1 / s 3) := by rw [map_div₀, map_div₀, hw0]
  have w384432 : pp D w s 0 1 ≤ w439130.w559789.o153732 D w s := le_max_left _ _
  have h := lt_of_le_of_lt w384432 hnn
  rw [w791923, w890153, hep, hα] at h
  have hA : 0 < n746359 w s := by rw [← h3s]; exact zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (w713276 3))
  have hμ0 : 0 < w (s 1 / s 3) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (div_ne_zero (w713276 1) (w713276 3)))
  have hμ1 : w (s 1 / s 3) ≤ 1 := by
    rw [map_div₀, h3s, div_le_iff₀ hA, one_mul]
    exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have h' : w (s 1 / s 3) ^ 2 * w (v407895 D (s 0 / s 1)) ^ 7 <
      w (s 1 / s 3) ^ 2 * (w (s 1 / s 3) * w (lam D s) ^ 7) := by
    simpa only [pow_two] using h
  have h7 := (mul_lt_mul_iff_right₀ (pow_pos hμ0 2)).1 h'
  exact w291411 (h7.trans_le (mul_le_of_le_one_left' hμ1))

theorem w135638 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
    (hu : w439130.w559789.w897359 D u) (hS : v652425) (h2 : w 2 < 1) (hap : v090508 2 w δ) (hfr : w702175 w δ q)
    (σ : Perm (Fin 4)) (w285542 : w135607 D w δ q u)
    (hq : ∀ (τ : Perm (Fin 4)) E, w293445 D w δ q (u ∘ τ) E → v885041 w (u ∘ τ) E ≤ w 2 ^ 49 * w439130.w559789.w492462 D w δ u) :
    w439130.w559789.w897359 D (u ∘ σ) ∧ w135607 D w δ q (u ∘ σ) ∧
    (∀ E, w293445 D w δ q (u ∘ σ) E → v885041 w (u ∘ σ) E ≤ w 2 ^ 49 * w439130.w559789.w492462 D w δ (u ∘ σ)) ∧
    w439130.w559789.f670928 D w (u ∘ σ) = w439130.w559789.f670928 D w u ∧ n746359 w (u ∘ σ) = n746359 w u := by
  have hR : w439130.w559789.w492462 D w δ (u ∘ σ) = w439130.w559789.w492462 D w δ u := (hS K F D u hu w δ q h2 hap hfr).2.1 σ
  refine ⟨w390193 hu σ, fun τ E hE => ?_, fun E hE => ?_,
    w364661 D w u σ, w120330 w u σ⟩
  · rw [hR]; exact w285542 (σ * τ) E hE
  · rw [hR]; exact hq σ E hE

theorem w952754 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) (b : Fin 4 → F)
    (hb : b ∈ [w859662 w u, w023256 (w859662 w u)]) :
    ∃ σ : Perm (Fin 4), b = u ∘ σ ∧ w439130.w559789.o153732 D w b = w439130.w559789.o153732 D w u ∧ w (b 0) ≤ w (b 1) ∧
      w (b 2 + b 3) = w (u 0 + u 1) ∧ w (lam D b) = w (lam D (w859662 w u)) := by
  obtain ⟨π, hπ, w298922, w237631⟩ := w242148 w u
  obtain ⟨w411156, w249091, w384432, w663212⟩ := w082158 w u
  have w546999 : w439130.w559789.o153732 D w (w859662 w u) = w439130.w559789.o153732 D w u := by
    unfold w439130.w559789.o153732
    rw [hπ, w683569, w683569]
    rcases w298922 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases w237631 with ⟨c, d⟩ | ⟨c, d⟩ <;>
      simp only [a, b, c, d, w846880 D w u 1 0,
        w846880 D w u 3 2]
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have w756347 : w859662 w u 0 + w859662 w u 1 = u 0 + u 1 := by
    rcases w411156 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]; ring
  have w816150 : w859662 w u 2 + w859662 w u 3 = u 2 + u 3 := by
    rcases w249091 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]; ring
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · refine ⟨π, hπ, w546999, w384432, ?_, rfl⟩
    rw [w816150, hsum, Valuation.map_neg]
  · set ρ : Perm (Fin 4) := swap 0 2 * swap 1 3 with hρ
    have w532917 : w023256 (w859662 w u) = w859662 w u ∘ ρ := by
      funext i
      fin_cases i <;> rfl
    have w713276 := (w390193 hu π).ne
    rw [← hπ] at w713276
    refine ⟨π * ρ, by rw [w532917, hπ]; rfl, ?_, w663212, ?_, ?_⟩
    · have w079759 : ρ 0 = 2 ∧ ρ 1 = 3 ∧ ρ 2 = 0 ∧ ρ 3 = 1 := by rw [hρ]; decide
      obtain ⟨e0, e1, e2, w694113⟩ := w079759
      rw [w532917, ← w546999]
      unfold w439130.w559789.o153732
      rw [w683569, w683569, e0, e1, e2,                           w694113]
      exact max_comm _ _
    · show w (w859662 w u 0 + w859662 w u 1) = _
      rw [w756347]
    · rw [w217165.w012082 D _ (w713276 1) (w713276 3), Valuation.map_neg]

theorem w625302 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F)
    (w050337 : w439130.w559789.w897359 D s) (hS : v652425) (hTi : w277112) (h2 : w 2 < 1) (hap : v090508 2 w δ)
    (hfr : w702175 w δ q) (w477112 : w135607 D w δ q s) (w546999 : w439130.w559789.o153732 D w s < w439130.w559789.f670928 D w s)
    (w569101 : ∀ E, w293445 D w δ q s E → v885041 w s E ≤ w 2 ^ 49 * w439130.w559789.w492462 D w δ s)
    (w254759 : w (s 0) ≤ w (s 1)) (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s)
    (hL : w (lam D s) ≠ 0) (Θ : Γ)
    (hΘ : if w (s 0 + s 1) < w (s 1) then
      w (s 1 * w793085 D δ s / lam D s) ^ 2 = Θ * w (s 1 / s 3) else w (s 1 / s 3) = Θ)
    (w356068 : Θ ≤ w (s 1 / s 3)) (w155282 : Θ < 1) :
    w (s 0 / s 1 * w563421 D s ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (s 1 / s 3) ^ 3) (Θ ^ 7) := by
  have w713276 := w050337.ne
  obtain ⟨w857782, w944431, w828013⟩ := hTi K F D s w050337 w δ q h2 hap hfr w477112 w546999
  obtain ⟨hep, w890153, hB⟩ := w144164 D w s w050337 h2 w254759 h2s h3s w857782
  split_ifs at hΘ with hcan
  · have h13 : w (s 1) ≤ w (s 3) := by
      rw [h3s]; exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
    have w752278 : w623087 D w s := ⟨w546999, hcan, lt_of_lt_of_le hcan h13⟩
    obtain ⟨hR, -, -, hlast⟩ := w828013 w752278
    obtain ⟨hK1, hK2⟩ := w237788 D w δ q s w050337 h2 w254759 h2s h3s
      hcan w546999 hR hlast w569101 w890153 hep hL Θ hΘ
    have hI := w419826 D w δ q hap hfr s w050337 h2 w254759 h2s h3s hcan
    have w513829 := w644710 D w s w050337 h2 w254759 h2s h3s hcan
    have hT := w946650 D w s w050337 h2 w254759 h2s h3s hcan w857782
    exact w324278 D w δ q s w050337 h2 w254759 h2s h3s hcan hL hT hI w513829 Θ hK1 hK2 hΘ w356068
  · subst hΘ
    have h1 : w (s 1) < n746359 w s := by
      have hA : 0 < n746359 w s := by
        rw [← h3s]; exact zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (w713276 3))
      have := w155282
      rwa [map_div₀, h3s, div_lt_one₀ hA] at this
    by_cases hT : w (v407895 D (s 0 / s 1)) ≤ w (s 1 / s 3) * w (lam D s)
    · exact le_trans (w742363 D w s w254759 w713276 hL hT) (le_max_right _ _)
    · replace hT := not_le.1 hT
      have w752278 : ¬ w623087 D w s := fun h => hcan h.2.1
      obtain ⟨-, hR⟩ := w944431 w752278
      have hz := (hS K F D s w050337 w δ q h2 hap hfr).2.2 w546999
      have w513829 := w206594 D w δ s w050337 h2 w254759 h1 h2s h3s w752278 hz hR w890153 hep hL
      have w387345 := w217314 D w δ q hap hfr s w050337 h2 w254759 h1 h2s h3s hT hB w513829
      exact le_trans (w808012 D w δ q s w050337 h2 w254759 h1 h2s h3s hcan hT w387345 w569101 hR w890153
        hep) (le_max_left _ _)


theorem w356316 : w176095 → w775528 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), w276563 D w δ q u L Θ → ∀ b ∈ [w859662 w u, w023256 (w859662 w u)], w (b 3) = n746359 w b →
      w (b 0 / b 1 * w563421 D b ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (b 1 / b 3) ^ 3) (Θ ^ 7) := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h b hb w233372
  obtain ⟨hsum, w147580⟩ := w428502 hG K F D u hu w δ q L Θ h
  obtain ⟨w356068, hΘ⟩ := w147580 b hb w233372
  obtain ⟨h2, hap, hfr, w285542, hq, hnn, hL, w262360, -, -, -, -, w155282⟩ := h
  have hS : v652425 := hG.1.2.1
  have hTi : w277112 := hG.1.2.2.2.2.2
  obtain ⟨σ, hσ, w995022, hb01, w865380, w514489⟩ := w952754 D w u hu b hb
  subst hσ
  obtain ⟨w754092, w586058, hqb, w128856, w503482⟩ :=
    w135638 D w δ q u hu hS h2 hap hfr σ w285542 hq
  have h2b : w ((u ∘ σ) 2) = n746359 w (u ∘ σ) := by
    have hlt : w ((u ∘ σ) 2 + (u ∘ σ) 3) < w (-((u ∘ σ) 3)) := by
      rw [w865380, Valuation.map_neg, w233372, w503482]; exact hsum
    have e : (u ∘ σ) 2 = ((u ∘ σ) 2 + (u ∘ σ) 3) + -((u ∘ σ) 3) := by ring
    rw [e, w.map_add_eq_of_lt_right hlt, Valuation.map_neg, w233372]
  have w546999 : w439130.w559789.o153732 D w (u ∘ σ) < w439130.w559789.f670928 D w (u ∘ σ) := by rw [w995022, w128856]; exact hnn
  exact w625302 D w δ q (u ∘ σ) w754092 hS hTi h2 hap hfr w586058 w546999 hqb hb01 h2b w233372
    (by rw [w514489, hL]; exact w262360) Θ hΘ w356068 w155282

theorem w565052 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : v090508 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h1 := h.add 1 (-1)
  rw [add_neg_cancel, w217165.w915121 h, Valuation.map_neg, map_one,
    max_self, mul_one, Nat.cast_ofNat] at h1
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact w.map_sub_le (by rw [Valuation.map_neg]; exact h1) (w217165.w235976 h)

theorem w278503 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : v090508 2 w δ) (w503105 : w 2 ≠ 0)
    {g x : F} (hg : g ≠ 0) (hx : x ≠ 0) :
    w (w403562 D δ g (-x) - w403562 D δ g x) ≤ w (v407895 D g) := by
  have h2 : (2 : F) ≠ 0 := fun e => w503105 (by rw [e, map_zero])
  have hm : w (δ (-x) + δ x - x * δ (-1)) ≤ w 2 * w x := by
    have := h.mul (-1) x
    rw [Nat.cast_ofNat, Valuation.map_neg, map_one, one_mul, neg_one_mul, neg_one_mul,
      sub_neg_eq_add] at this
    exact this
  have e : w403562 D δ g (-x) - w403562 D δ g x =
      ((δ (-x) + δ x - x * δ (-1)) / x + δ (-1)) * v407895 D g / 2 := by
    unfold w403562 symbol v407895
    rw [Derivation.map_neg]
    field_simp
    ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 w503105), map_mul, mul_comm (w (v407895 D g))]
  refine mul_le_mul' ?_ le_rfl
  refine (w.map_add _ _).trans (max_le ?_ (w565052 h))
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 hx)]
  exact hm

theorem w228620 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : v090508 2 w δ) (w503105 : w 2 ≠ 0)
    {r k : F} (hr : r ≠ 0) (hk : k ≠ 0) :
    w (w403562 D δ (r * k) k - w403562 D δ r k) ≤ w (v407895 D k) := by
  have hm := w217165.w164805 D h hr hk hk
  rw [w217165.w115506, sub_zero] at hm
  have e : w403562 D δ (r * k) k - w403562 D δ r k = (symbol D δ (r * k) k - symbol D δ r k) / 2 := by
    unfold w403562; ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 w503105), mul_comm (w (v407895 D k))]
  exact hm

theorem w966527 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (hq : w702175 w δ q) {g k : F}
    (hg : g ≠ 0) (hk : k ≠ 0) :
    w (w403562 D δ g k) ^ 2 ≤ max (w (v489398 D δ q g k)) (max (w (v407895 D g)) (w (v407895 D k)) ^ 2) := by
  have w094685 : ∀ y : F, y ≠ 0 → w (q y / y ^ 2) ≤ 1 := fun y hy => by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hy) 2)]
    exact hq.bound y
  have e : w403562 D δ g k ^ 2 = v489398 D δ q g k - (q g / g ^ 2 * v407895 D k ^ 2 +
      q k / k ^ 2 * v407895 D g ^ 2 + v407895 D g * v407895 D k) := by
    unfold v489398; ring
  have hM1 : w (v407895 D g) ≤ max (w (v407895 D g)) (w (v407895 D k)) := le_max_left _ _
  have hM2 : w (v407895 D k) ≤ max (w (v407895 D g)) (w (v407895 D k)) := le_max_right _ _
  rw [← map_pow, e]
  refine (w.map_sub _ _).trans (max_le_max le_rfl ?_)
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)
  · rw [map_mul, map_pow]
    exact (mul_le_mul' (w094685 g hg) (pow_le_pow_left' hM2 2)).trans_eq (one_mul _)
  · rw [map_mul, map_pow]
    exact (mul_le_mul' (w094685 k hk) (pow_le_pow_left' hM1 2)).trans_eq (one_mul _)
  · rw [map_mul, sq]
    exact mul_le_mul' hM1 hM2

theorem w908306 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (h : v090508 2 w δ)
    (hfr : w702175 w δ q) (w503105 : w 2 ≠ 0) {r x : F} (hr : r ≠ 0) (hx : x ≠ 0) :
    w (w403562 D δ r x) ^ 2 ≤ max (w (v489398 D δ q (r * -x) (-x)))
      (max (w (v407895 D r)) (w (v407895 D x)) ^ 2) := by
  set M := max (w (v407895 D r)) (w (v407895 D x)) with w357003
  have hnx : -x ≠ 0 := neg_ne_zero.2 hx
  have hom : v407895 D (-x) = v407895 D x := by unfold v407895; rw [map_neg, neg_div_neg_eq]
  have hf := w966527 D hfr (mul_ne_zero hr hnx) hnx
  have hM : max (w (v407895 D (r * -x))) (w (v407895 D (-x))) ≤ M := by
    rw [w217165.w329352 D hr hnx, hom]
    exact max_le ((w.map_add _ _).trans le_rfl) (le_max_right _ _)
  have w986238 := w228620 D h w503105 hr hnx
  rw [hom] at w986238
  have w779527 := w278503 D h w503105 hr hx
  have e : w403562 D δ r x = w403562 D δ (r * -x) (-x) - (w403562 D δ (r * -x) (-x) - w403562 D δ r (-x)) -
      (w403562 D δ r (-x) - w403562 D δ r x) := by ring
  have h1 : w (w403562 D δ r x) ≤ max (w (w403562 D δ (r * -x) (-x))) M := by
    rw [e]
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans (max_le (le_max_left _ _) ?_)) ?_)
    · exact le_max_of_le_right (w986238.trans (le_max_right _ _))
    · exact le_max_of_le_right (w779527.trans (le_max_left _ _))
  rcases le_max_iff.1 h1 with h2 | h2
  · exact (pow_le_pow_left' h2 2).trans (hf.trans (max_le_max le_rfl (pow_le_pow_left' hM 2)))
  · exact le_max_of_le_right (pow_le_pow_left' h2 2)

theorem w566251 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : v090508 2 w δ) (w503105 : w 2 ≠ 0)
    {Θ : Γ} {r x : F} (hr : r ≠ 0) (hx : x ≠ 0) (hg : 1 + r ≠ 0) (hl : v407895 D x ≠ 0)
    (hr1 : w r = 1) (hg1 : w (1 + r) ≤ 1) (hΘ : Θ ≤ w x)
    (h5 : w ((1 + r) * x * w403562 D δ x ((1 + r) * x) / v407895 D x) ^ 2 = Θ * w x) :
    w (w403562 D δ r x) ≤ w (v407895 D x) := by
  have h2 : (2 : F) ≠ 0 := fun e => w503105 (by rw [e, map_zero])
  have w815067 : w (v407895 D x) ≠ 0 := (Valuation.ne_zero_iff w).2 hl
  have hxw : w x ≠ 0 := (Valuation.ne_zero_iff w).2 hx
  set l := w (v407895 D x) with w004168
  set J := w (w403562 D δ x ((1 + r) * x)) with w094489
  set g := w (1 + r) with w799495
  have w679729 : (g * J) ^ 2 * w x ^ 2 = Θ * w x * l ^ 2 := by
    rw [← h5, map_div₀, map_mul, map_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 w815067)]
    simp only [mul_pow]
    rw [mul_right_comm]
  have hY : (g * J) ^ 2 * w x ^ 2 ≤ l ^ 2 * w x ^ 2 := by
    rw [w679729, sq (w x), mul_comm (l ^ 2)]
    exact mul_le_mul' (mul_le_mul' hΘ le_rfl) le_rfl
  have hA : g * J ≤ l := by
    have := (mul_le_mul_iff_left₀ (pow_pos (zero_lt_iff.2 hxw) 2)).1 hY
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 this
  have e1 : r * symbol D δ r x =
      (1 + r) * symbol D δ (1 + r) x + (δ r - δ (1 + r)) * v407895 D x := by
    have hD : D (1 + r) = D r := by rw [map_add, Derivation.map_one_eq_zero, zero_add]
    unfold symbol v407895
    rw [hD]
    field_simp
    ring
  have hd : w (δ r - δ (1 + r)) ≤ w 2 := by
    have ha := h.add 1 r
    rw [Nat.cast_ofNat, map_one, hr1, max_self, mul_one] at ha
    have e : δ r - δ (1 + r) = -(δ (1 + r) - δ 1 - δ r) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rw [Valuation.map_neg]; exact ha) (w217165.w235976 h)
  have e2 := w217165.w164805 D h hg hx hx
  rw [w217165.w115506, sub_zero] at e2
  have w694113 : symbol D δ ((1 + r) * x) x = -(2 * w403562 D δ x ((1 + r) * x)) := by
    rw [w217165.w938710 D δ ((1 + r) * x) x]
    unfold w403562
    rw [mul_div_cancel₀ _ h2]
  have w033666 : r * symbol D δ r x = -((1 + r) * (symbol D δ ((1 + r) * x) x - symbol D δ (1 + r) x))
      + (1 + r) * -(2 * w403562 D δ x ((1 + r) * x)) + (δ r - δ (1 + r)) * v407895 D x := by
    rw [e1, ← w694113]; ring
  have hS : w (symbol D δ r x) ≤ w 2 * l := by
    have w574061 : w (r * symbol D δ r x) = w (symbol D δ r x) := by rw [map_mul, hr1, one_mul]
    rw [← w574061, w033666]
    refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)
    · rw [Valuation.map_neg, map_mul]
      exact (mul_le_mul' hg1 e2).trans_eq (one_mul _)
    · rw [map_mul, Valuation.map_neg, map_mul]
      calc g * (w 2 * J) = w 2 * (g * J) := by rw [mul_left_comm]
        _ ≤ w 2 * l := mul_le_mul' le_rfl hA
    · rw [map_mul]
      exact mul_le_mul' hd le_rfl
  unfold w403562
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 w503105), mul_comm]
  exact hS

theorem w323482 {a J l t H two : Γ} (hl : l ≠ 0)
    (w513829 : (J * l) ^ 2 ≤ max H ((l * max 1 t) ^ 2))
    (hH : a ^ 2 * H ^ 7 ≤ two ^ 7 * l ^ 14) (hT : a ^ 2 * t ^ 14 ≤ two ^ 7) :
    a ^ 2 * J ^ 14 ≤ max (two ^ 7) (a ^ 2) := by
  have w308160 : 0 < l ^ 14 := zero_lt_iff.2 (pow_ne_zero _ hl)
  rcases le_max_iff.1 w513829 with h | h
  · refine le_max_of_le_left ?_
    rw [← mul_le_mul_iff_left₀ w308160]
    calc a ^ 2 * J ^ 14 * l ^ 14 = a ^ 2 * ((J * l) ^ 2) ^ 7 := by
          rw [← pow_mul, mul_pow, mul_assoc]
      _ ≤ a ^ 2 * H ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
      _ ≤ two ^ 7 * l ^ 14 := hH
  · have w055339 : J ≤ max 1 t := by
      have h' := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 h
      rw [mul_comm l] at h'
      exact (mul_le_mul_iff_left₀ (zero_lt_iff.2 hl)).1 h'
    rcases le_max_iff.1 w055339 with h1 | h1
    · exact le_max_of_le_right ((mul_le_mul' le_rfl (pow_le_one' h1 14)).trans_eq (mul_one _))
    · exact le_max_of_le_left ((mul_le_mul' le_rfl (pow_le_pow_left' h1 14)).trans hT)

theorem w822112 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) (w387038 : F) (h23 : w (b 2) = w (b 3)) :
    w ((b 2 * b 0 * b 1 * b 3) ^ 2 * (w387038 / b 2) ^ 7 / b 2) =
      w (b 0 / b 1) ^ 2 * w (b 1 / b 3) ^ 4 * w w387038 ^ 7 := by
  have e : (b 2 * b 0 * b 1 * b 3) ^ 2 * (w387038 / b 2) ^ 7 / b 2 =
      (b 0 / b 1) ^ 2 * (b 1 / b 3) ^ 4 * (b 3 / b 2) ^ 6 * w387038 ^ 7 := by
    field_simp [hb 0, hb 1, hb 2, hb 3]
  have e1 : w (b 3 / b 2) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 (hb 3))]
  rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, e1, one_pow, mul_one]

theorem w528740 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [w859662 w u, w023256 (w859662 w u)], ∃ τ : Perm (Fin 4), b = u ∘ τ := by
  intro b hb
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), w859662 w u = u ∘ τ :=
    ⟨(if w (u 1) < w (u 0) then swap 0 1 else 1) * (if w (u 3) < w (u 2) then swap 2 3 else 1),
      by unfold w859662; rw [Perm.coe_mul]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨τ, hτ⟩
  · refine ⟨τ * (swap 0 2 * swap 1 3), ?_⟩
    rw [w217165.w605359, hτ, Perm.coe_mul, Perm.coe_mul]
    funext i
    fin_cases i <;> rfl

theorem w563187 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [w859662 w u, w023256 (w859662 w u)], w (b 0) ≤ w (b 1) := by
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · unfold w859662
    split_ifs with h1 h2
    · exact h1.le
    · exact h1.le
    · exact not_lt.1 h1
    · exact not_lt.1 h1
  · show w (w859662 w u 2) ≤ w (w859662 w u 3)
    unfold w859662
    split_ifs <;> first | exact le_of_lt (by assumption) | exact not_lt.1 (by assumption)

theorem w799034 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (L : Γ)
    (hL : w (lam D (w859662 w u)) = L) : ∀ b ∈ [w859662 w u, w023256 (w859662 w u)], w (lam D b) = L := by
  intro b hb
  obtain ⟨τ, hτ⟩ := w528740 w u (w859662 w u) (by simp)
  have hs : ∀ i, w859662 w u i ≠ 0 := fun i => by rw [hτ]; exact hu _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact hL
  · rw [← hL]
    show w (v407895 D (w859662 w u 3 / w859662 w u 1)) = w (v407895 D (w859662 w u 1 / w859662 w u 3))
    rw [← inv_div, w217165.w569940 D (div_ne_zero (hs 1) (hs 3)),
      Valuation.map_neg]

theorem w225414 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : v489398 D δ q g h = v489398 D δ q h g := by
  unfold v489398 w403562 symbol
  ring

theorem w688416 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) (E : F) (h23 : w (b 2) = w (b 3)) :
    w ((b 0 * b 1 * b 2 * b 3) ^ 2 * (E / b 2) ^ 7 / b 0) =
      w (b 0 / b 1) * w (b 1 / b 3) ^ 3 * w E ^ 7 := by
  have e : (b 0 * b 1 * b 2 * b 3) ^ 2 * (E / b 2) ^ 7 / b 0 =
      b 0 / b 1 * (b 1 / b 3) ^ 3 * (b 3 / b 2) ^ 5 * E ^ 7 := by
    field_simp [hb 0, hb 1, hb 2, hb 3]
    try ring
  have e1 : w (b 3 / b 2) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 (hb 3))]
  rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, e1, one_pow, mul_one]

theorem w091893 {a t L H E Θ two : Γ} (ha : a ≤ 1) (hΘ : Θ ≤ 1) (w423507 : Θ ≠ 0)
    (hl : L ≠ 0) (hH : a ^ 2 * H ^ 7 ≤ two ^ 7 * L ^ 14)
    (hn : (a * Θ ^ 3 * E ^ 7) ^ 7 ≤ two ^ 49 * (Θ ^ 28 * L ^ 98))
    (hs : t * L ^ 2 ≤ max E (a * Θ * H)) : a * t ^ 7 ≤ two ^ 7 := by
  have hn1 : a * Θ ^ 3 * E ^ 7 ≤ two ^ 7 * Θ ^ 4 * L ^ 14 := by
    rw [show two ^ 49 * (Θ ^ 28 * L ^ 98) = (two ^ 7 * Θ ^ 4 * L ^ 14) ^ 7 by
      simp only [mul_pow, ← pow_mul]; rw [mul_assoc]] at hn
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 hn
  have hE : a * E ^ 7 ≤ two ^ 7 * L ^ 14 := by
    have h3 : (0 : Γ) < Θ ^ 3 := zero_lt_iff.2 (pow_ne_zero 3 w423507)
    rw [← mul_le_mul_iff_left₀ h3]
    calc a * E ^ 7 * Θ ^ 3 = a * Θ ^ 3 * E ^ 7 := mul_right_comm _ _ _
      _ ≤ two ^ 7 * Θ ^ 4 * L ^ 14 := hn1
      _ = two ^ 7 * L ^ 14 * Θ ^ 3 * Θ := by rw [pow_succ Θ 3]; ac_rfl
      _ ≤ two ^ 7 * L ^ 14 * Θ ^ 3 := mul_le_of_le_one_right' hΘ
  have w308160 : 0 < L ^ 14 := zero_lt_iff.2 (pow_ne_zero _ hl)
  rw [← mul_le_mul_iff_left₀ w308160]
  have e : a * t ^ 7 * L ^ 14 = a * (t * L ^ 2) ^ 7 := by
    rw [mul_pow, ← pow_mul, mul_assoc]
  rw [e]
  rcases le_max_iff.1 hs with h | h
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' h 7)).trans hE
  · calc a * (t * L ^ 2) ^ 7 ≤ a * (a * Θ * H) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
      _ = a * a ^ 7 * Θ ^ 7 * H ^ 7 := by rw [mul_pow, mul_pow]; ac_rfl
      _ = a ^ 6 * a ^ 2 * Θ ^ 7 * H ^ 7 := by rw [← pow_succ', ← pow_add]
      _ = (a ^ 6 * Θ ^ 7) * (a ^ 2 * H ^ 7) := by ac_rfl
      _ ≤ 1 * (two ^ 7 * L ^ 14) :=
        mul_le_mul' (mul_le_one' (pow_le_one' ha 6) (pow_le_one' hΘ 7)) hH
      _ = two ^ 7 * L ^ 14 := one_mul _

theorem w797625 {A B C : Γ} (hB : B ≤ 1) (hC : C < 1) (hA : A ≠ 0) :
    C * (A * B) < A := by
  calc C * (A * B) ≤ C * A := mul_le_mul' le_rfl (mul_le_of_le_one_right' hB)
    _ < 1 * A := (mul_lt_mul_iff_left₀ (zero_lt_iff.2 hA)).2 hC
    _ = A := one_mul A

theorem w874127 (hG : w176095) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) {w : Valuation F Γ}
    {δ q : F → F} {L Θ : Γ} (h : w276563 D w δ q u L Θ) {b : Fin 4 → F}
    (hb : b ∈ [w859662 w u, w023256 (w859662 w u)]) (h3 : w (b 3) = n746359 w b)
    (hc : ¬ w (b 0 + b 1) < w (b 1)) :
    w ((b 0 / b 1) ^ 2 * w721339 D δ b ^ 14) ≤ max (w 2 ^ 7) (w (b 0 / b 1) ^ 2) := by
  have w147580 := (w428502 hG K F D u hu w δ q L Θ h).2 b hb h3
  obtain ⟨h21, hap, hfr, -, w247376, -, hL, w262360, -, w181890, w423507, -, w650868⟩ := id h
  have w279899 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have w503105 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 w279899
  obtain ⟨τ, hτ⟩ := w528740 w u b hb
  have w156631 : ∀ i, b i ≠ 0 := fun i => by rw [hτ]; exact hu.ne _
  have hsum : b 0 + b 1 + b 2 + b 3 = 0 := by
    have := hu.eq
    rw [← Equiv.sum_comp τ, Fin.sum_univ_four] at this
    rw [hτ]; exact this
  have w078566 := w563187 w u b hb
  have w605702 := w799034 D w u hu.ne L hL b hb
  have w815067 : w (v407895 D (b 1 / b 3)) = L := w605702
  have hx : b 1 / b 3 ≠ 0 := div_ne_zero (w156631 1) (w156631 3)
  have hr : b 0 / b 1 ≠ 0 := div_ne_zero (w156631 0) (w156631 1)
  rw [if_neg hc] at w147580
  have hμ := w147580.2
  have w487771 : w (b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (w156631 3)
  have w628755 : w (b 1) < w (b 3) := by
    have : w (b 1 / b 3) < 1 := hμ ▸ w650868
    rwa [map_div₀, div_lt_one₀ (zero_lt_iff.2 w487771)] at this
  have w254759 : w (b 0 + b 1) = w (b 1) :=
    le_antisymm ((w.map_add _ _).trans (max_le w078566 le_rfl)) (not_lt.1 hc)
  have h23 : w (b 2) = w (b 3) := by
    apply w217165.w308986 w (a := b 3) (b := b 2)
    rw [show b 3 + b 2 = -(b 0 + b 1) by linear_combination hsum, Valuation.map_neg, w254759]
    exact w628755
  have w373713 : w (b 0) < w (b 2) := h23 ▸ lt_of_le_of_lt w078566 w628755
  have w900836 : w (b 1) < w (b 2) := h23 ▸ w628755
  set c : Perm (Fin 4) := swap 0 1 * swap 0 2 with w839225
  set v := b ∘ ⇑c with w826706
  have w961853 : v 0 = b 2 := rfl
  have hv1 : v 1 = b 0 := rfl
  have w291978 : v 2 = b 1 := rfl
  have w677075 : v 3 = b 3 := rfl
  have hσ : u ∘ ⇑(τ * c) = v := by rw [Perm.coe_mul, w826706, hτ]; rfl
  have w752278 : ∀ i, ¬ w623087 D w (w694462 i v) := by
    intro i hN
    obtain ⟨-, h1, h2⟩ := hN
    fin_cases i
    · change w (b 2 + b 0) < w (b 0) at h1
      rw [w.map_add_eq_of_lt_left w373713] at h1
      exact absurd (h1.trans w373713) (lt_irrefl _)
    · change w (b 2 + b 1) < w (b 1) at h1
      rw [w.map_add_eq_of_lt_left w900836] at h1
      exact absurd (h1.trans w900836) (lt_irrefl _)
    · change w (b 2 + b 3) < w (b 0) at h2
      rw [show b 2 + b 3 = -(b 0 + b 1) by linear_combination hsum, Valuation.map_neg, w254759]
        at h2
      exact absurd (lt_of_le_of_lt w078566 h2) (lt_irrefl _)
  have w491845 : w (v 0) = n746359 w v := by
    rw [w961853, w826706, w217165.w694820 w b c c.surjective, ← h3, h23]
  have hIs : w293445 D w δ q v (v674267 D δ q v / v 0) := Or.inr ⟨w752278, Or.inl ⟨w491845, rfl⟩⟩
  have hn := w247376 (τ * c) (v674267 D δ q v / v 0) (by rw [hσ]; exact hIs)
  rw [hσ, w181890] at hn
  unfold v885041 v674267 at hn
  rw [Fin.prod_univ_four, w961853, hv1, w291978, w677075, w822112 w b w156631 _ h23, hμ] at hn
  set H := w (v489398 D δ q (-b 0 / b 3) (-b 1 / b 3)) with w736681
  have hn' : w (b 0 / b 1) ^ 2 * Θ ^ 4 * H ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * L ^ 14 := by
    rw [show w 2 ^ 49 * (Θ ^ 28 * L ^ 98) = (w 2 ^ 7 * Θ ^ 4 * L ^ 14) ^ 7 by
      simp only [mul_pow, ← pow_mul]; rw [mul_assoc]] at hn
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 hn
  have hH : w (b 0 / b 1) ^ 2 * H ^ 7 ≤ w 2 ^ 7 * L ^ 14 := by
    rw [mul_right_comm _ (Θ ^ 4), mul_right_comm (w 2 ^ 7)] at hn'
    exact (mul_le_mul_iff_left₀ (zero_lt_iff.2 (pow_ne_zero 4 w423507))).1 hn'
  have hj := w908306 D hap hfr w503105 hr hx
  have w986238 : b 0 / b 1 * -(b 1 / b 3) = -b 0 / b 3 := by field_simp [w156631 1]
  rw [w986238, ← neg_div] at hj
  have hα : w (v407895 D (b 0 / b 1)) = w (w563421 D b) * L := by
    unfold w563421; rw [map_div₀, w605702, div_mul_cancel₀ _ w262360]
  have hM : max (w (v407895 D (b 0 / b 1))) (w (v407895 D (b 1 / b 3))) ≤ L * max 1 (w (w563421 D b)) := by
    have hl' : w (v407895 D (b 1 / b 3)) = L := w605702
    rw [hα, hl', mul_comm (w (w563421 D b))]
    exact max_le ((mul_le_mul' le_rfl (le_max_right _ _)))
      ((mul_le_mul' le_rfl (le_max_left _ _)).trans_eq' (mul_one _))
  have w513829 : (w (w721339 D δ b) * L) ^ 2 ≤ max H ((L * max 1 (w (w563421 D b))) ^ 2) := by
    have e : w (w721339 D δ b) * L = w (w403562 D δ (b 0 / b 1) (b 1 / b 3)) := by
      unfold w721339; rw [map_div₀, w605702, div_mul_cancel₀ _ w262360]
    rw [e]
    exact hj.trans (max_le_max le_rfl (pow_le_pow_left' hM 2))
  have w350689 : w (b 0 / b 1) ≤ 1 := by
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 (w156631 1))]; exact w078566
  rw [map_mul, map_pow, map_pow]
  by_cases w038255 : 1 < w (w563421 D b)
  swap
  ·
    have e : max 1 (w (w563421 D b)) = max (1 : Γ) 0 := by
      rw [max_eq_left (not_lt.1 w038255), max_eq_left zero_le']
    rw [e] at w513829
    have w404670 : w (b 0 / b 1) ^ 2 * (0 : Γ) ^ 14 ≤ w 2 ^ 7 := by
      rw [zero_pow (by norm_num), mul_zero]; exact zero_le'
    exact w323482 w262360 w513829 hH w404670
  have w788170 : L < w (v407895 D (b 0 / b 1)) := by
    rw [hα]
    calc L = 1 * L := (one_mul L).symm
      _ < w (w563421 D b) * L := (mul_lt_mul_iff_left₀ (zero_lt_iff.2 w262360)).2 w038255
  have w718240 : w (v407895 D (b 0 / b 1)) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' w788170)
  have hs : b 2 / b 3 = -1 - b 1 / b 3 - b 0 / b 1 * (b 1 / b 3) := by
    field_simp [w156631 1, w156631 3]
    first
      | linear_combination hsum
      | linear_combination -hsum
      | linear_combination b 3 * hsum
      | linear_combination -(b 3 * hsum)
  have w252782 : D (b 1 / b 3) = v407895 D (b 1 / b 3) * (b 1 / b 3) := by
    unfold v407895; rw [div_mul_cancel₀ _ hx]
  have w378662 : D (b 0 / b 1) = v407895 D (b 0 / b 1) * (b 0 / b 1) := by
    unfold v407895; rw [div_mul_cancel₀ _ hr]
  have w121947 : D (b 2 / b 3) = -(v407895 D (b 1 / b 3) * (b 1 / b 3)) -
      (b 0 / b 1 * (v407895 D (b 1 / b 3) * (b 1 / b 3)) +
        b 1 / b 3 * (v407895 D (b 0 / b 1) * (b 0 / b 1))) := by
    rw [hs, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero, Derivation.leibniz, w252782, w378662]
    simp only [smul_eq_mul]
    ring
  have w803544 : w (b 2 / b 3) = 1 := by rw [map_div₀, h23, div_self w487771]
  have w719298 : w (b 1 / b 3) = Θ := hμ
  have w893703 : Θ ≤ 1 := w650868.le
  have hβ : w (v407895 D (b 2 / b 3)) < w (v407895 D (b 0 / b 1)) := by
    have hxl : w (v407895 D (b 1 / b 3) * (b 1 / b 3)) < w (v407895 D (b 0 / b 1)) := by
      rw [map_mul, w815067, w719298]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' w893703) w788170
    have eβ : w (v407895 D (b 2 / b 3)) = w (D (b 2 / b 3)) := by
      unfold v407895; rw [map_div₀, w803544, div_one]
    rw [eβ, w121947]
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ ?_)
    · rw [Valuation.map_neg]; exact hxl
    · refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' w350689) hxl
      · rw [map_mul, map_mul, w719298]
        exact w797625 w350689 w650868 w718240
  have w152636 : w (w868153 D b) = w (v407895 D (b 0 / b 1)) := by
    unfold w868153; exact w.map_add_eq_of_lt_left hβ
  have w456160 : ∀ i, ¬ w623087 D w (w694462 i b) := by
    intro i hN
    obtain ⟨-, h1, -⟩ := hN
    fin_cases i
    · change w (b 0 + b 1) < w (b 1) at h1
      exact hc h1
    · change w (b 0 + b 2) < w (b 2) at h1
      rw [w.map_add_eq_of_lt_right w373713] at h1
      exact lt_irrefl _ h1
    · change w (b 0 + b 3) < w (b 3) at h1
      rw [w.map_add_eq_of_lt_right (h23 ▸ w373713)] at h1
      exact lt_irrefl _ h1
  set X := v674267 D δ q (b ∘ swap 0 2) with w836095
  have w244328 : w X = H := by
    rw [w836095, w736681]
    unfold v674267
    rw [w225414]
    rfl
  set E' := b 0 * X / b 2 + v407895 D (b 1 / b 3) * w868153 D b with w656409
  have w043288 : w293445 D w δ q b (b 0 * X / b 2 ^ 2 + v407895 D (b 1 / b 3) * w868153 D b / b 2) :=
    Or.inr ⟨w456160, Or.inr ⟨h3 ▸ lt_of_le_of_lt w078566 w628755, h23.trans h3, h3, rfl⟩⟩
  have hn2 := w247376 τ _ (by rw [← hτ]; exact w043288)
  rw [← hτ, w181890] at hn2
  have w038366 : b 0 * X / b 2 ^ 2 + v407895 D (b 1 / b 3) * w868153 D b / b 2 = E' / b 2 := by
    rw [w656409]; field_simp [w156631 2]; try ring
  unfold v885041 at hn2
  rw [w038366, Fin.prod_univ_four, w688416 w b w156631 _ h23, w719298] at hn2
  have hsplit : w (w563421 D b) * L ^ 2 ≤ max (w E') (w (b 0 / b 1) * Θ * H) := by
    have e1 : v407895 D (b 1 / b 3) * w868153 D b = E' - b 0 * X / b 2 := by rw [w656409]; ring
    have e2 : w (v407895 D (b 1 / b 3) * w868153 D b) = w (w563421 D b) * L ^ 2 := by
      rw [map_mul, w152636, hα, w815067, sq]; ac_rfl
    have w694113 : w (b 0 * X / b 2) = w (b 0 / b 1) * Θ * H := by
      have e : b 0 * X / b 2 = b 0 / b 1 * (b 1 / b 3) * (b 3 / b 2) * X := by
        field_simp [w156631 1, w156631 2, w156631 3]
        try ring
      have w033666 : w (b 3 / b 2) = 1 := by
        rw [map_div₀, h23, div_self w487771]
      rw [e, map_mul, map_mul, map_mul, w033666, mul_one, w719298, w244328]
    rw [← e2, e1, ← w694113]
    exact w.map_sub _ _
  have w122025 := w091893 w350689 w893703 w423507 w262360 hH hn2 hsplit
  have hT : w (b 0 / b 1) ^ 2 * w (w563421 D b) ^ 14 ≤ w 2 ^ 7 := by
    have w532894 : w 2 ^ 7 ≤ 1 := pow_le_one' h21.le 7
    calc w (b 0 / b 1) ^ 2 * w (w563421 D b) ^ 14 = (w (b 0 / b 1) * w (w563421 D b) ^ 7) ^ 2 := by
          rw [mul_pow, ← pow_mul]
      _ ≤ (w 2 ^ 7) ^ 2 := pow_le_pow_left' w122025 2
      _ = w 2 ^ 7 * w 2 ^ 7 := sq _
      _ ≤ w 2 ^ 7 * 1 := mul_le_mul' le_rfl w532894
      _ = w 2 ^ 7 := mul_one _
  exact w323482 w262360 w513829 hH hT

theorem w872465 : w176095 → w775528 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), w276563 D w δ q u L Θ → ∀ b ∈ [w859662 w u, w023256 (w859662 w u)], w (b 3) = n746359 w b →
      w ((b 0 / b 1) ^ 2 * w721339 D δ b ^ 14) ≤ max (w 2 ^ 7) (w (b 0 / b 1) ^ 2) := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h b hb h3
  have w147580 := (w428502 hG K F D u hu w δ q L Θ h).2 b hb h3
  have hP := w356316 hG K F D u hu w δ q L Θ h b hb h3
  obtain ⟨h21, hap, hfr, -, w247376, -, hL, w262360, -, w181890, w423507, -, w155282⟩ := id h
  have w279899 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have w503105 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 w279899
  obtain ⟨τ, hτ⟩ := w528740 w u b hb
  have w156631 : ∀ i, b i ≠ 0 := fun i => by rw [hτ]; exact hu.ne _
  have hsum : b 0 + b 1 + b 2 + b 3 = 0 := by
    have := hu.eq
    rw [← Equiv.sum_comp τ, Fin.sum_univ_four] at this
    rw [hτ]; exact this
  have hoff : b 0 + b 1 ≠ 0 := by
    rw [hτ]; exact hu.off _ _ (fun e => absurd (τ.injective e) (by decide))
  have w078566 := w563187 w u b hb
  have hb1 := w156631 1
  have w924906 := w156631 3
  have w605702 := w799034 D w u hu.ne L hL b hb
  have hl : v407895 D (b 1 / b 3) ≠ 0 := fun e => w262360 (by rw [← w605702]; unfold lam; rw [e, map_zero])
  have hx : b 1 / b 3 ≠ 0 := div_ne_zero (w156631 1) (w156631 3)
  have hr : b 0 / b 1 ≠ 0 := div_ne_zero (w156631 0) (w156631 1)
  by_cases hc : w (b 0 + b 1) < w (b 1)
  ·
    rw [if_pos hc] at w147580
    refine w217165.w527600 b ?_
    have hg : 1 + b 0 / b 1 ≠ 0 := by
      rw [show 1 + b 0 / b 1 = (b 0 + b 1) / b 1 by rw [add_div, div_self (w156631 1), add_comm]]
      exact div_ne_zero hoff (w156631 1)
    have w574061 : b 1 * w793085 D δ b / lam D b = (1 + b 0 / b 1) * (b 1 / b 3) *
        w403562 D δ (b 1 / b 3) ((1 + b 0 / b 1) * (b 1 / b 3)) / v407895 D (b 1 / b 3) := by
      rw [show (1 + b 0 / b 1) * (b 1 / b 3) = (b 0 + b 1) / b 3 by field_simp; try ring]
      unfold w793085 lam
      field_simp
      try ring
    have hr1 : w (b 0 / b 1) = 1 := by
      rw [map_div₀, w217165.w308986 w (a := b 1) (b := b 0)
        (by rw [add_comm]; exact hc), div_self ((Valuation.ne_zero_iff w).2 (w156631 1))]
    have hg1 : w (1 + b 0 / b 1) ≤ 1 := by
      rw [show 1 + b 0 / b 1 = (b 0 + b 1) / b 1 by
          rw [add_div, div_self (w156631 1), add_comm], map_div₀,
        div_le_one₀ ((Valuation.pos_iff w).2 (w156631 1))]
      exact hc.le
    have hj := w566251 D hap w503105 hr hx hg hl hr1 hg1 w147580.1 (w574061 ▸ w147580.2)
    unfold w721339 lam
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 hl)]
    exact hj
  ·
    exact w874127 hG hu h hb h3 hc

theorem w006808 (hG : w176095) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) {w : Valuation F Γ}
    {δ q : F → F} {L Θ : Γ} (h : w276563 D w δ q u L Θ) : One D w δ u L Θ := by
  obtain ⟨hs, w147580⟩ := w428502 hG K F D u hu w δ q L Θ h
  have h2 := w057747 hG K F D u hu w δ q L Θ h
  have h3 := w356316 hG K F D u hu w δ q L Θ h
  have h4 := w872465 hG K F D u hu w δ q L Θ h
  have w264725 : ∀ b ∈ [w859662 w u, w023256 (w859662 w u)], w960669 D w δ b Θ := fun b hb w233372 =>
    ⟨(w147580 b hb w233372).1, h2 b hb w233372, h3 b hb w233372, h4 b hb w233372, (w147580 b hb w233372).2⟩
  exact ⟨h.2.2.2.2.2.2.1, hs, w264725 _ (by simp), w264725 _ (by simp)⟩

theorem w429162 (hG : w176095) (hQ : w200138) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u)
    (w552858 : w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e)) {B : Set F} (hB : w439130.w559789.v929462 u ⊆ B)
    (C : w280684 D B fun δ q => w606219 D δ q u)
    (hz : ∀ y, w439130.w559789.o153732 D (C.S y).w579066 u < w439130.w559789.f670928 D (C.S y).w579066 u ∧
      ∀ d, w439130.w559789.o153732 D ((C.S y).w d) u < w439130.w559789.f670928 D ((C.S y).w d) u) :
    ∃ L, L ≠ 0 ∧ w875373 L = 0 ∧ ∀ y, (C.S y).w579066 (lam D (w859662 (C.S y).w579066 u)) = L ∧
      ∀ d, (C.S y).w d (lam D (w859662 ((C.S y).w d) u)) = L := by
  have hI := w777117 hG hQ K F D u hu w552858 B hB C hz
  have w513829 := w619963 hG hQ K F D u hu w552858 B hB C hz
  have w713276 : ∀ y, lam D (w859662 (C.S y).w579066 u) ≠ 0 := by
    intro y h0
    obtain ⟨q0, w190203⟩ := (w217165.w415805 hG hQ K F D u hu w552858 B hB C y).1
    have w800715 := ((w217165.w415805 hG hQ K F D u hu w552858 B hB C y).2 q0 w190203).1
    have w387345 : (C.S y).w579066 2 < 1 := by simpa using (C.S y).small
    have hH := w693916 hG K F D u hu (C.S y).w579066 (C.S y).δ0 q0 w387345 (C.S y).w121116 w190203 w800715 (hz y).1
    exact hH.1 (by rw [h0, map_zero])
  have hK := w603218 C (fun y => lam D (w859662 (C.S y).w579066 u)) w713276
    (fun y d hd => w513829 y d hd) (fun y d y' d' he => hI.2 y d y' d' he)
  refine ⟨(C.S C.root).w579066 (lam D (w859662 (C.S C.root).w579066 u)),
    (Valuation.ne_zero_iff _).mpr (w713276 C.root), (C.S C.root).w342915 _, fun y => ?_⟩
  have hc : (C.S y).w579066 (lam D (w859662 (C.S y).w579066 u)) =
      (C.S C.root).w579066 (lam D (w859662 (C.S C.root).w579066 u)) :=
    w461213 _ _ ((Valuation.ne_zero_iff _).mpr (w713276 y))
      ((Valuation.ne_zero_iff _).mpr (w713276 C.root)) (hK y).1
      (((C.S y).w342915 _).trans ((C.S C.root).w342915 _).symm)
  refine ⟨hc, fun d => ?_⟩
  rw [← hI.1 y d, ← hc]
  exact w461213 _ _ ((Valuation.ne_zero_iff _).mpr (w713276 y))
    ((Valuation.ne_zero_iff _).mpr (w713276 y)) ((C.S y).size d _)
    (((hK y).2 d).trans ((C.S y).w342915 _).symm)

theorem w951544 : w176095 → w200138 → w608355 fun {_ _} _ _ _ {D} u {_} C =>
    ∀ x, w439130.w559789.o153732 D (C.S x).w579066 u < w439130.w559789.f670928 D (C.S x).w579066 u → ∀ y,
      w439130.w559789.o153732 D (C.S y).w579066 u < w439130.w559789.f670928 D (C.S y).w579066 u ∧
      ∀ d, w439130.w559789.o153732 D ((C.S y).w d) u < w439130.w559789.f670928 D ((C.S y).w d) u := by
  intro hG hQ K F _ _ _ _ _ D u w871936 w552858 B hB C x hx y
  have w424931 : ∀ a b, (∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) →
      (w439130.w559789.o153732 D (C.S a).w579066 u < w439130.w559789.f670928 D (C.S a).w579066 u ∧
        ∀ e, w439130.w559789.o153732 D ((C.S a).w e) u < w439130.w559789.f670928 D ((C.S a).w e) u) →
      (w439130.w559789.o153732 D (C.S b).w579066 u < w439130.w559789.f670928 D (C.S b).w579066 u ∧
        ∀ e, w439130.w559789.o153732 D ((C.S b).w e) u < w439130.w559789.f670928 D ((C.S b).w e) u) := by
    rintro a b ⟨e, e', hE⟩ ha
    exact w154119 hG hQ w871936 w552858 hB C b e' (w317772 w871936.ne C hE (ha.2 e))
  have w689599 : ∀ a b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) a b →
      (w439130.w559789.o153732 D (C.S a).w579066 u < w439130.w559789.f670928 D (C.S a).w579066 u ∧
        ∀ e, w439130.w559789.o153732 D ((C.S a).w e) u < w439130.w559789.f670928 D ((C.S a).w e) u) →
      (w439130.w559789.o153732 D (C.S b).w579066 u < w439130.w559789.f670928 D (C.S b).w579066 u ∧
        ∀ e, w439130.w559789.o153732 D ((C.S b).w e) u < w439130.w559789.f670928 D ((C.S b).w e) u) := by
    intro a b hab ha
    induction hab with
    | refl => exact ha
    | tail _ hbc ih => exact w424931 _ _ hbc ih
  have w266882 : ∀ b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) C.root b →
      Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) b C.root := by
    intro b hb
    induction hb with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨e, e', hE⟩ := hbc
      exact Relation.ReflTransGen.head ⟨e', e, C.symm _ _ hE⟩ ih
  have hPx : w439130.w559789.o153732 D (C.S x).w579066 u < w439130.w559789.f670928 D (C.S x).w579066 u ∧
      ∀ e, w439130.w559789.o153732 D ((C.S x).w e) u < w439130.w559789.f670928 D ((C.S x).w e) u := by
    refine ⟨hx, fun e => ?_⟩
    have := w445379 (C.S x) e w871936.ne 1 (by simpa using hx)
    simpa using this
  have w895930 := w689599 x C.root (w266882 x (C.conn x)) hPx
  exact w689599 C.root y (C.conn y) w895930

theorem w322811 : w176095 → w200138 → w608355 fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, w439130.w559789.o153732 D (C.S y).w579066 u < w439130.w559789.f670928 D (C.S y).w579066 u ∧
      ∀ d, w439130.w559789.o153732 D ((C.S y).w d) u < w439130.w559789.f670928 D ((C.S y).w d) u) →
    ∀ L, L ≠ 0 → w875373 L = 0 → (∀ y, (C.S y).w579066 (lam D (w859662 (C.S y).w579066 u)) = L ∧
      ∀ d, (C.S y).w d (lam D (w859662 ((C.S y).w d) u)) = L) →
    ∃ X, X ≠ 0 ∧ w875373 X = 0 ∧ X < L ^ 98 ∧ ∀ y, w439130.w559789.w492462 D (C.S y).w579066 (C.S y).δ0 u = X := by
  intro hG hQ K F _ _ _ _ _ D u w871936 w552858 B hB C hz L hL w270582 w980278
  have hQ' := hQ K F D u w871936 w552858 B hB C
  obtain ⟨X, w221785⟩ := hQ'.1.1
  obtain ⟨t, hBt, -⟩ := C.w928708 C.root
  obtain ⟨d⟩ := w217165.w175607 (C.S C.root) hBt.1
  have hBA := w217165.w076096 hG hQ K F D u w871936 w552858 B hB C C.root d
  have hX : X ≠ 0 := by rw [← w221785 C.root]; exact hBA.2
  have w966046 : w875373 X = 0 := by
    have hodd : w875373 (w439130.w559789.w492462 D ((C.S C.root).w d) ((C.S C.root).δ d) u) = 0 :=
      hQ'.1.2 C.root |>.1 d
    rw [← w221785 C.root, ← hBA.1]; exact hodd
  refine ⟨X, hX, w966046, ?_, w221785⟩
  have htwo := w217165.w793764 (C.S C.root) d
  have w387345 : (C.S C.root).w d 2 < 1 := by rw [htwo]; simpa using (C.S C.root).small
  have hBC := (w217165.w819069 hG hQ K F D u w871936 w552858 B hB C C.root d).1
  have hnn := (hz C.root).2 d
  have hH := w693916 hG K F D u w871936 ((C.S C.root).w d) ((C.S C.root).δ d) (C.q C.root d)
    w387345 ((C.S C.root).ap d) (C.frob C.root d) hBC hnn
  have hT := hG.1.2.2.2.2.2 K F D u w871936 ((C.S C.root).w d) ((C.S C.root).δ d) (C.q C.root d)
    w387345 ((C.S C.root).ap d) (C.frob C.root d) hBC hnn
  have hep := hH.2.2.1
  rw [(w980278 C.root).2 d] at hep
  have w721173 := (w034625 ((C.S C.root).w d) u (w871936.ne 0)).1
  rw [← w221785 C.root, ← hBA.1]
  have w566668 : L ^ 7 ≠ 0 := pow_ne_zero 7 hL
  have w243946 : (L ^ 7) ^ 14 = L ^ 98 := by rw [← pow_mul]
  by_cases hN : w623087 D ((C.S C.root).w d) u
  · obtain ⟨hR, hjs, -⟩ := hT.2.2 hN
    rw [hR, ← w243946]
    set s := v081207 ((C.S C.root).w d) u
    set e := w439130.w559789.f670928 D ((C.S C.root).w d) u
    have w671154 : s * e ≠ 0 := fun h0 => by rw [h0] at hjs; exact not_lt.2 zero_le hjs
    have h1 : (s * e) ^ 6 * w439130.w559789.w541482 D ((C.S C.root).w d) ((C.S C.root).δ d) u ^ 8 <
        (s * e) ^ 14 := by
      rw [show (s * e) ^ 14 = (s * e) ^ 6 * (s * e) ^ (7 + 1) by rw [← pow_add]]
      exact w989040 (pow_ne_zero 6 w671154) (w459990 hjs 7)
    refine lt_of_lt_of_le h1 (pow_le_pow_left' ?_ 14)
    rw [hep]
    calc s * (s * L ^ 7) ≤ 1 * (1 * L ^ 7) := by gcongr
      _ = L ^ 7 := by rw [one_mul, one_mul]
  · obtain ⟨hs1, hR⟩ := hT.2.1 hN
    rw [hR, ← w243946, hep]
    set s := v081207 ((C.S C.root).w d) u
    have h1 : s * (s * L ^ 7) < L ^ 7 :=
      calc s * (s * L ^ 7) ≤ 1 * (s * L ^ 7) := by gcongr
        _ = s * L ^ 7 := one_mul _
        _ < L ^ 7 := mul_lt_of_lt_one_left (zero_lt_iff.2 w566668) hs1
    have := w459990 h1 13
    exact this

theorem w572363 : w176095 → w200138 → w608355 fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, w439130.w559789.o153732 D (C.S y).w579066 u < w439130.w559789.f670928 D (C.S y).w579066 u ∧
      ∀ d, w439130.w559789.o153732 D ((C.S y).w d) u < w439130.w559789.f670928 D ((C.S y).w d) u) →
    ∀ L, L ≠ 0 → w875373 L = 0 → (∀ y, (C.S y).w579066 (lam D (w859662 (C.S y).w579066 u)) = L ∧
      ∀ d, (C.S y).w d (lam D (w859662 ((C.S y).w d) u)) = L) →
    ∃ Θ, Θ ≠ 0 ∧ w875373 Θ = 0 ∧ Θ < 1 ∧ ∀ y, w439130.w559789.w492462 D (C.S y).w579066 (C.S y).δ0 u = Θ ^ 28 * L ^ 98 := by
  intro hG hQ K F _ _ _ _ _ D u w871936 w552858 B hB C hz L hL w270582 w980278
  obtain ⟨X, hX, w966046, w032724, w221785⟩ := w322811 hG hQ K F D u w871936 w552858 B hB C hz L hL w270582 w980278
  obtain ⟨Θ, hΘ, w248932, w433214, -⟩ := w023325 hX hL w966046 w270582
  refine ⟨Θ, hΘ, w248932, ?_, fun y => by rw [w221785 y, w433214]⟩
  by_contra hc
  have h1 : (1 : Γ) ≤ Θ ^ 28 := by
    have := pow_le_pow_left' (not_lt.1 hc) 28
    rwa [one_pow] at this
  have h2 : L ^ 98 ≤ X := by
    rw [w433214]
    calc L ^ 98 = 1 * L ^ 98 := (one_mul _).symm
      _ ≤ Θ ^ 28 * L ^ 98 := mul_le_mul' h1 le_rfl
  exact absurd w032724 (not_lt.2 h2)

theorem w498957 {x Θ L : Γ} (hΘ : Θ ≤ 1) (h : x ^ 7 ≤ Θ ^ 4 * L ^ 7) :
    x ^ 14 ≤ Θ ^ 4 * L ^ 14 := by
  calc x ^ 14 = (x ^ 7) ^ 2 := by rw [← pow_mul]
    _ ≤ (Θ ^ 4 * L ^ 7) ^ 2 := pow_le_pow_left₀ zero_le h 2
    _ = (Θ ^ 4) ^ 2 * L ^ 14 := by rw [mul_pow, ← pow_mul L]
    _ ≤ Θ ^ 4 * L ^ 14 :=
      mul_le_mul' (by rw [sq]; exact mul_le_of_le_one_left' (pow_le_one₀ zero_le hΘ)) le_rfl

theorem w028612 {x Θ L : Γ} (hΘ : Θ ≤ 1) (h : x ^ 2 = Θ * L ^ 2) :
    x ^ 14 ≤ Θ ^ 4 * L ^ 14 := by
  calc x ^ 14 = (x ^ 2) ^ 7 := by rw [← pow_mul]
    _ = Θ ^ 7 * L ^ 14 := by rw [h, mul_pow, ← pow_mul]
    _ ≤ Θ ^ 4 * L ^ 14 := mul_le_mul' (pow_le_pow_right_of_le_one' hΘ (by norm_num)) le_rfl

theorem w972520 {t y Θ L : Γ} (h : y ^ 14 ≤ Θ ^ 4 * L ^ 14) :
    (t * y ^ 2) ^ 7 ≤ t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
  calc (t * y ^ 2) ^ 7 = t ^ 7 * y ^ 14 := by rw [mul_pow, ← pow_mul]
    _ ≤ t ^ 7 * (Θ ^ 4 * L ^ 14) := mul_le_mul' le_rfl h
    _ = t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by rw [← pow_mul L, mul_assoc]

theorem w976001 {t b x Θ L : Γ} (hb : b ^ 7 ≤ Θ ^ 4) (hx : x ^ 7 ≤ Θ ^ 4 * L ^ 7)
    (hΘ : Θ ≤ 1) : (t * (b * L * x)) ^ 7 ≤ t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
  have h4 : Θ ^ 4 ≤ 1 := pow_le_one₀ zero_le hΘ
  calc (t * (b * L * x)) ^ 7 = t ^ 7 * b ^ 7 * L ^ 7 * x ^ 7 := by simp only [mul_pow]; ac_rfl
    _ ≤ t ^ 7 * Θ ^ 4 * L ^ 7 * (Θ ^ 4 * L ^ 7) := by gcongr
    _ ≤ t ^ 7 * Θ ^ 4 * L ^ 7 * (1 * L ^ 7) := by gcongr
    _ = t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
      rw [one_mul, mul_assoc (t ^ 7 * Θ ^ 4), ← pow_add, ← pow_mul]

theorem w041387 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : v489398 D δ q g h = v489398 D δ q h g := by
  unfold v489398
  rw [w554125 D δ g h]
  ring

theorem w024256 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (frob : w702175 w δ q) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) : w (v489398 D δ q g h) ≤ size D w δ g h ^ 2 := by
  have w466850 : w (q g / g ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hg) 2)]
    exact frob.bound g
  have w626589 : w (q h / h ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hh) 2)]
    exact frob.bound h
  have w527557 : w (w403562 D δ g h) ≤ size D w δ g h := le_max_left _ _
  have w601798 : w (v407895 D g) ≤ size D w δ g h := le_max_of_le_right (le_max_left _ _)
  have w352859 : w (v407895 D h) ≤ size D w δ g h := le_max_of_le_right (le_max_right _ _)
  unfold v489398
  refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left₀ zero_le w527557 2
  · rw [map_mul, map_pow, sq (size D w δ g h)]
    calc w (q g / g ^ 2) * w (v407895 D h) ^ 2 ≤ 1 * (size D w δ g h * size D w δ g h) :=
          mul_le_mul' w466850 (by rw [sq]; exact mul_le_mul' w352859 w352859)
      _ = _ := one_mul _
  · rw [map_mul, map_pow, sq (size D w δ g h)]
    calc w (q h / h ^ 2) * w (v407895 D g) ^ 2 ≤ 1 * (size D w δ g h * size D w δ g h) :=
          mul_le_mul' w626589 (by rw [sq]; exact mul_le_mul' w601798 w601798)
      _ = _ := one_mul _
  · rw [map_mul, sq]; exact mul_le_mul' w601798 w352859

theorem w782693 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (w628094 : v090508 2 w δ) (w503105 : w 2 ≠ 0)
    {x k : F} (hx : x ≠ 0) (hk : k ≠ 0) :
    w (w403562 D δ (1 / x) k) ≤ max (w (w403562 D δ x k)) (w (v407895 D k)) := by
  have a := w867593 D w628094 w503105 hx hk
  have e : w403562 D δ (1 / x) k = (w403562 D δ x k + w403562 D δ (1 / x) k) - w403562 D δ x k := by ring
  rw [e]
  exact (w.map_sub _ _).trans (max_le (le_max_of_le_right a) (le_max_left _ _))

theorem w157941 {F : Type} [Field F] {w : Valuation F Γ} {a b : F} {M : Γ}
    (ha : w a ^ 7 ≤ M) (hb : w b ^ 7 ≤ M) : w (a + b) ^ 7 ≤ M := by
  refine (pow_le_pow_left₀ zero_le (w.map_add a b) 7).trans ?_
  rcases le_total (w a) (w b) with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

theorem w451899 {F : Type} [Field F] {w : Valuation F Γ} {a b : F} {M : Γ}
    (ha : w a ^ 7 ≤ M) (hb : w b ^ 7 ≤ M) : w (a - b) ^ 7 ≤ M := by
  rw [sub_eq_add_neg]
  exact w157941 ha (by rw [Valuation.map_neg]; exact hb)

theorem w348376 {c x y K : Γ} {n : ℕ} (hx : (c * x) ^ n ≤ K) (hy : (c * y) ^ n ≤ K) :
    (c * max x y) ^ n ≤ K := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem w441512 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hsum : b 0 + b 1 + b 2 + b 3 = 0)
    (hs0 : b 0 + b 1 ≠ 0) :
    w868153 D b * (((b 0 + b 1) / b 3 + -b 1 / b 3) * (1 + (b 0 + b 1) / b 3)) =
      (b 0 + b 1) / b 3 * ((1 + 2 * ((b 0 + b 1) / b 3) + -b 1 / b 3) *
        v407895 D ((b 0 + b 1) / b 3) - (1 + (b 0 + b 1) / b 3) * v407895 D (-b 1 / b 3)) := by
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have e2 : b 2 = -(b 0 + b 1 + b 3) := by linear_combination hsum
  have w396930 : b 0 + b 1 + b 3 ≠ 0 := by
    intro h; apply h2; rw [e2, h, neg_zero]
  unfold w868153
  rw [w217165.w521431 D h0 h1, w217165.w521431 D h2 h3,
    w217165.w521431 D hs0 h3, neg_div, w187797,
    w217165.w521431 D h1 h3]
  rw [e2]
  unfold v407895
  simp only [map_neg, map_add]
  field_simp
  ring

theorem w391839 {F : Type} [Field F] {β U a l g w459039 w367924 w248530 w249891 : F} (hU : U ≠ 0)
    (hg : g * ((β + U) * (1 + β)) = β * ((1 + 2 * β + U) * a - (1 + β) * l))
    (hX : w248530 = β ^ 2 * w459039 + β * l * (a - l))
    (hY : w249891 = (β / U) ^ 2 * w367924 + β / U * -l * ((a - l) - -l)) :
    l * g * ((β + U) * (1 + β)) = w248530 - U ^ 2 * w249891 - 2 * (β ^ 2 * w459039) +
      β ^ 2 * (w367924 + w459039 - l ^ 2) + 2 * (β * l * (β * a)) := by
  rw [show l * g * ((β + U) * (1 + β)) = l * (g * ((β + U) * (1 + β))) by ring, hg, hX, hY]
  field_simp
  ring

theorem w233124 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (s : Fin 4 → F) (h1b : 1 + (s 0 + s 1) / s 3 ≠ 0) :
    w057948 D δ q s * (1 + (s 0 + s 1) / s 3) ^ 2 =
      ((s 0 + s 1) / s 3) ^ 2 * v489398 D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3) +
      (s 0 + s 1) / s 3 * v407895 D (-s 1 / s 3) * (v407895 D ((s 0 + s 1) / s 3) - v407895 D (-s 1 / s 3)) := by
  unfold w057948; dsimp only
  exact div_mul_cancel₀ _ (pow_ne_zero 2 h1b)

theorem w894074 (hG : w176095) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u)
    {w : Valuation F Γ} {δ q : F → F} (h2 : w 2 < 1) (w628094 : v090508 2 w δ) (frob : w702175 w δ q)
    {U β : F} (hU : U ≠ 0) (hβ : β ≠ 0) :
    w (v489398 D δ q (1 / U) (β / U) + v489398 D δ q U β - v407895 D U ^ 2) ≤
      w 2 * max (w (w403562 D δ U β)) (max (w (v407895 D U)) (w (v407895 D β))) ^ 2 := by
  have w739633 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rw [map_ofNat, map_zero] at h
    exact h
  have w503105 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 w739633
  have w635146 := hG.1.1.2.1 K F D u hu w δ q h2 w628094 frob
  have hiU : 1 / U ≠ 0 := one_div_ne_zero hU
  have w187227 : v407895 D (1 / U) = -v407895 D U := by
    rw [one_div]; exact w217165.w569940 D hU
  have wi : w (v407895 D (1 / U)) = w (v407895 D U) := by rw [w187227, Valuation.map_neg]
  have w359042 : w (w403562 D δ U β) ≤ max (w (w403562 D δ U β)) (max (w (v407895 D U)) (w (v407895 D β))) :=
    le_max_left _ _
  have mU : w (v407895 D U) ≤ max (w (w403562 D δ U β)) (max (w (v407895 D U)) (w (v407895 D β))) :=
    le_max_of_le_right (le_max_left _ _)
  have w734432 : w (v407895 D β) ≤ max (w (w403562 D δ U β)) (max (w (v407895 D U)) (w (v407895 D β))) :=
    le_max_of_le_right (le_max_right _ _)
  have w325909 : w (w403562 D δ (1 / U) β) ≤ max (w (w403562 D δ U β)) (max (w (v407895 D U)) (w (v407895 D β))) :=
    (w782693 D w628094 w503105 hU hβ).trans (max_le w359042 w734432)
  have w009100 : size D w δ U β ≤ max (w (w403562 D δ U β)) (max (w (v407895 D U)) (w (v407895 D β))) :=
    max_le w359042 (max_le mU w734432)
  have w008340 : size D w δ (1 / U) β ≤ max (w (w403562 D δ U β)) (max (w (v407895 D U)) (w (v407895 D β))) :=
    max_le w325909 (max_le (wi ▸ mU) w734432)
  have w594636 : size D w δ β (1 / U) ≤ max (w (w403562 D δ U β)) (max (w (v407895 D U)) (w (v407895 D β))) := by
    refine max_le ?_ (max_le w734432 (wi ▸ mU))
    rw [w554125 D δ β (1 / U), Valuation.map_neg]; exact w325909
  have w729000 : size D w δ (1 / U) (1 / U) ≤
      max (w (w403562 D δ U β)) (max (w (v407895 D U)) (w (v407895 D β))) := by
    refine max_le ?_ (max_le (wi ▸ mU) (wi ▸ mU))
    have : w403562 D δ (1 / U) (1 / U) = 0 := by
      unfold w403562; rw [w217165.w115506]; simp
    rw [this, map_zero]; exact zero_le
  have w569454 : size D w δ 1 β ≤ max (w (w403562 D δ U β)) (max (w (v407895 D U)) (w (v407895 D β))) := by
    refine max_le ((w299381 D w628094 w503105 β).trans w734432) (max_le ?_ w734432)
    have : v407895 D 1 = 0 := by unfold v407895; rw [Derivation.map_one_eq_zero, zero_div]
    rw [this, map_zero]; exact zero_le
  have e1 := (w635146 β (1 / U) (1 / U) hβ hiU hiU).1
  have e2 := (w635146 (1 / U) (1 / U) (1 / U) hiU hiU hiU).2.2.1
  have w694113 := (w635146 U β (1 / U) hU hβ hiU).1
  have w033666 := (w635146 1 β 1 one_ne_zero hβ one_ne_zero).1
  rw [mul_one_div_cancel hU] at w694113
  rw [mul_one] at w033666
  rw [wi, w187227, neg_sq] at e2
  have w180622 : v489398 D δ q (1 / U) (β / U) = v489398 D δ q (β * (1 / U)) (1 / U) := by
    rw [w041387, mul_one_div]
  have w651116 : v489398 D δ q β (1 / U) = v489398 D δ q (1 / U) β := w041387 D δ q _ _
  have e : v489398 D δ q (1 / U) (β / U) + v489398 D δ q U β - v407895 D U ^ 2 =
      (v489398 D δ q (β * (1 / U)) (1 / U) - v489398 D δ q β (1 / U) - v489398 D δ q (1 / U) (1 / U)) +
      (v489398 D δ q (1 / U) (1 / U) - v407895 D U ^ 2) -
      (v489398 D δ q 1 β - v489398 D δ q U β - v489398 D δ q (1 / U) β) -
      (v489398 D δ q 1 β - v489398 D δ q 1 β - v489398 D δ q 1 β) := by
    rw [w180622, w651116]; ring
  rw [e]
  refine w.map_sub_le (w.map_sub_le (w.map_add_le ?_ ?_) ?_) ?_
  · exact e1.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (max_le w594636 w729000) 2))
  · exact e2.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le mU 2))
  · exact w694113.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (max_le w009100 w008340) 2))
  · exact w033666.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (max_le w569454 w569454) 2))

example {Θ : Γ} (h : Θ ≤ 1) : Θ ^ 7 ≤ Θ ^ 4 := pow_le_pow_right_of_le_one' h (by norm_num)
example {t : Γ} (h : t ≤ 1) : t ^ 7 ≤ 1 := pow_le_one₀ zero_le h

theorem w696813 (hG : w176095) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u)
    {w : Valuation F Γ} {δ q : F → F} {L Θ : Γ} (h : w276563 D w δ q u L Θ)
    (hO : One D w δ u L Θ) (w890153 : v081207 w u = 1) :
    w (w868153 D u) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * L ^ 7 := by
  obtain ⟨h2, w628094, frob, -, w247376, hnn, -, w262360, -, w181890, -, -, w650868⟩ := h
  obtain ⟨w605702, hs, w119855, -⟩ := hO
  have h0 := hu.ne 0; have h1 := hu.ne 1; have h2' := hu.ne 2; have h3 := hu.ne 3
  have w739633 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rw [map_ofNat, map_zero] at h
    exact h
  have w503105 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 w739633
  have w511238 : w 2 ≤ 1 := h2.le
  have w342517 : Θ ≤ 1 := w650868.le
  have hle := w217165.w726496 w u
  have w143865 : n746359 w u ≠ 0 := ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff w).2 h0) (hle 0))
  have w159613 : min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) = n746359 w u := by
    unfold v081207 at w890153; rwa [div_eq_one_iff_eq w143865] at w890153
  have w628058 : max (w (u 0)) (w (u 1)) = n746359 w u := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    have := min_le_left (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3)))
    rwa [w159613] at this
  have w052495 : max (w (u 2)) (w (u 3)) = n746359 w u := by
    refine le_antisymm (max_le (hle 2) (hle 3)) ?_
    have := min_le_right (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3)))
    rwa [w159613] at this
  have w498682 : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq; rw [Fin.sum_univ_four] at this; linear_combination this
  have w249091 : w (u 2 + u 3) < n746359 w u := by rw [w498682, Valuation.map_neg]; exact hs
  have w704676 : w (u 0) = w (u 1) := by
    by_contra hc
    have := w.map_add_of_distinct_val hc
    rw [w628058] at this; rw [this] at hs; exact lt_irrefl _ hs
  have w417024 : w (u 2) = w (u 3) := by
    by_contra hc
    have := w.map_add_of_distinct_val hc
    rw [w052495] at this; rw [this] at w249091; exact lt_irrefl _ w249091
  have w579066 : w (u 0) = n746359 w u := by rw [← w628058, w704676, max_self]
  have w247127 : w (u 1) = n746359 w u := by rw [← w704676]; exact w579066
  have w260211 : w (u 2) = n746359 w u := by rw [← w052495, w417024, max_self]
  have w850106 : w (u 3) = n746359 w u := by rw [← w417024]; exact w260211
  have wall : ∀ i, w (u i) = n746359 w u := by
    intro i; fin_cases i
    exacts [w579066, w247127, w260211, w850106]
  have rat : ∀ i j, w (u i / u j) = 1 := fun i j => by rw [map_div₀, wall i, wall j, div_self w143865]
  have hc : w (u 0 + u 1) < w (u 1) := by rw [w247127]; exact hs
  have w066416 : w859662 w u = u := by unfold w859662; simp [w704676, w417024]
  rw [w066416] at w605702 w119855
  obtain ⟨-, c2, w915672, -, w383179⟩ := w119855 w850106
  rw [if_pos hc, rat 1 3, mul_one] at w383179
  rw [rat 1 3, one_pow, div_one, map_mul, rat 0 1, one_mul, map_pow] at w915672
  have w978027 : max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ≤ Θ ^ 4 :=
    max_le (mul_le_of_le_one_left' (pow_le_one₀ zero_le w511238))
      (pow_le_pow_right_of_le_one' w342517 (by norm_num))
  have w948453 : Θ ^ 4 ≤ 1 := pow_le_one₀ zero_le w342517
  have w709575 : w ((u 0 + u 1) / u 3) ^ 7 ≤ Θ ^ 4 := c2.trans w978027
  have hs0 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have w814361 : ((u 0 + u 1) / u 3) ≠ 0 := div_ne_zero hs0 h3
  have w416294 : (-u 1 / u 3) ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have hl : v407895 D (-u 1 / u 3) = lam D u := by
    rw [neg_div, w187797]; rfl
  have wl : w (v407895 D (-u 1 / u 3)) = L := by rw [hl, w605702]
  have w740422 : lam D u ≠ 0 := fun e => w262360 (by rw [← w605702, e, map_zero])
  have w909964 : w (v407895 D (u 0 / u 1)) ^ 7 ≤ Θ ^ 4 * L ^ 7 := by
    have e : v407895 D (u 0 / u 1) = w563421 D u * lam D u := by
      unfold w563421; exact (div_mul_cancel₀ _ w740422).symm
    rw [e, map_mul, w605702, mul_pow]
    exact mul_le_mul' (w915672.trans w978027) le_rfl
  have w617872 : w (((u 0 + u 1) / u 3) * v407895 D ((u 0 + u 1) / u 3)) ^ 7 ≤ Θ ^ 4 * L ^ 7 := by
    have e := w733161 D hu.ne hs0
    have e' : ((u 0 + u 1) / u 3) * v407895 D ((u 0 + u 1) / u 3) = ((u 0 + u 1) / u 3) * v407895 D (-u 1 / u
        3) + u 1 / u 3 * (u 0 / u 1 * v407895 D (u 0 / u 1)) := by
      rw [← e]; ring
    rw [e']
    refine w157941 ?_ ?_
    · rw [map_mul, wl, mul_pow]; exact mul_le_mul' w709575 le_rfl
    · rw [map_mul, map_mul, rat 1 3, rat 0 1, one_mul, one_mul]; exact w909964
  have w965009 : (w ((u 0 + u 1) / u 3) * w (w403562 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3))) ^ 14 ≤ Θ ^ 4 * L
      ^ 14 := by
    have w431667 : u 1 * w793085 D δ u = ((u 0 + u 1) / u 3) * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) := by
      unfold w793085; field_simp
    rw [w431667, map_div₀, w605702, div_pow] at w383179
    have w104194 : w (((u 0 + u 1) / u 3) * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 = Θ * L ^ 2 :=
      (div_eq_iff (pow_ne_zero 2 w262360)).1 w383179
    have w426023 := w869902 D w628094 w503105 (div_ne_zero h1 h3) w814361
    rw [← neg_div] at w426023
    have w400025 : w ((u 0 + u 1) / u 3) * w (w403562 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
        max (w (((u 0 + u 1) / u 3) * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (w (((u 0 + u 1) / u
            3) * v407895 D ((u 0 + u 1) / u 3))) := by
      rw [← map_mul]
      have e : ((u 0 + u 1) / u 3) * w403562 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) = ((u 0 + u 1) / u 3)
          * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) +
          ((u 0 + u 1) / u 3) * (w403562 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) - w403562 D δ (u 1 / u 3) ((u 0
              + u 1) / u 3)) := by ring
      rw [e]
      refine (w.map_add _ _).trans (max_le_max le_rfl ?_)
      rw [map_mul, map_mul]; exact mul_le_mul' le_rfl w426023
    refine (pow_le_pow_left₀ zero_le w400025 14).trans ?_
    rcases le_total (w (((u 0 + u 1) / u 3) * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (w (((u 0 +
        u 1) / u 3) * v407895 D ((u 0 + u 1) / u 3))) with hh | hh
    · rw [max_eq_right hh]; exact w498957 w342517 w617872
    · rw [max_eq_left hh]; exact w028612 w342517 w104194
  have w880329 : (w ((u 0 + u 1) / u 3) * w (v407895 D (-u 1 / u 3))) ^ 14 ≤ Θ ^ 4 * L ^ 14 :=
    w498957 w342517 (by rw [wl, mul_pow]; exact mul_le_mul' w709575 le_rfl)
  have w290492 : (w ((u 0 + u 1) / u 3) * w (v407895 D ((u 0 + u 1) / u 3))) ^ 14 ≤ Θ ^ 4 * L ^ 14 :=
    w498957 w342517 (by rw [← map_mul]; exact w617872)
  have hM : (w ((u 0 + u 1) / u 3) * max (w (w403562 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w (v407895
      D (-u 1 / u 3))) (w (v407895 D ((u 0 + u 1) / u 3))))) ^ 14 ≤
      Θ ^ 4 * L ^ 14 := w348376 w965009 (w348376 w880329 w290492)

  have hK : w 2 ^ 49 * w439130.w559789.w492462 D w δ u = (w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7) ^ 7 := by
    rw [w181890]; simp only [mul_pow, ← pow_mul, mul_assoc, Nat.reduceMul]
  have w798197 : w623087 D w u := ⟨hnn, hc, by rw [w850106, ← w247127]; exact hc⟩
  have hac := w217165.w960589 u
  have w745417 : w623087 D w (w023256 u) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [w217165.w034172, hac, w217165.w993674]
      exact hnn
    · show w (u 2 + u 3) < w (u 3)
      rw [w850106]; exact w249091
    · show w (u 2 + u 3) < w (u 1)
      rw [w247127]; exact w249091
  have w314287 : w (w057948 D δ q u) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := w247376 1 (w057948 D δ q u / u 0)
    simp only [Equiv.Perm.coe_one, Function.comp_id] at n
    have n' := n (Or.inl ⟨w798197, rfl⟩)
    rw [hK] at n'
    unfold v885041 at n'
    have V := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
    have w679729 : (∏ i, u i) ^ 2 * (w057948 D δ q u / u 0) ^ 7 / u 0 =
        w057948 D δ q u ^ 7 * ((u 1 / u 0) ^ 2 * (u 2 / u 0) ^ 2 * (u 3 / u 0) ^ 2) := by
      rw [Fin.prod_univ_four]; field_simp
    rw [w679729] at V
    simp only [map_mul, map_pow, rat, one_pow, mul_one] at V
    exact V
  have N2 : w (w057948 D δ q (w023256 u)) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := w247376 (swap 0 2 * swap 1 3) (w057948 D δ q (w023256 u) / w023256 u 0)
    rw [← hac] at n
    have n' := n (Or.inl ⟨w745417, rfl⟩)
    rw [hK] at n'
    unfold v885041 at n'
    have V := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
    have w679729 : (∏ i, w023256 u i) ^ 2 * (w057948 D δ q (w023256 u) / w023256 u 0) ^ 7 / w023256 u 0 =
        w057948 D δ q (w023256 u) ^ 7 * ((u 3 / u 2) ^ 2 * (u 0 / u 2) ^ 2 * (u 1 / u 2) ^ 2) := by
      rw [Fin.prod_univ_four]
      show (u 2 * u 3 * u 0 * u 1) ^ 2 * (w057948 D δ q (w023256 u) / u 2) ^ 7 / u 2 = _
      field_simp
    rw [w679729] at V
    simp only [map_mul, map_pow, rat, one_pow, mul_one] at V
    exact V
  have w568848 : 1 + ((u 0 + u 1) / u 3) = -u 2 / u 3 := by
    field_simp; linear_combination w498682
  have h1b : 1 + ((u 0 + u 1) / u 3) ≠ 0 := by rw [w568848]; exact div_ne_zero (neg_ne_zero.2 h2') h3
  have w655586 : w (1 + ((u 0 + u 1) / u 3)) = 1 := by rw [w568848, neg_div, Valuation.map_neg, rat]
  have w584233 : ((u 0 + u 1) / u 3) + (-u 1 / u 3) = u 0 / u 3 := by ring
  have w017406 : w (((u 0 + u 1) / u 3) + (-u 1 / u 3)) = 1 := by rw [w584233, rat]
  have w708880 : w (-u 1 / u 3) = 1 := by rw [neg_div, Valuation.map_neg, rat]
  have hX := w233124 D δ q u h1b
  have hY := w233124 D δ q (w023256 u)
    (show 1 + (u 2 + u 3) / u 1 ≠ 0 by
      rw [show 1 + (u 2 + u 3) / u 1 = -u 0 / u 1 by
        field_simp; linear_combination hu.eq.symm.trans (Fin.sum_univ_four u) |>.symm]
      exact div_ne_zero (neg_ne_zero.2 h0) h1)

  simp only [show w023256 u 0 = u 2 from rfl, show w023256 u 1 = u 3 from rfl,
    show w023256 u 3 = u 1 from rfl] at hY
  have w210182 : -u 3 / u 1 = 1 / (-u 1 / u 3) := by field_simp
  have w576473 : (u 2 + u 3) / u 1 = ((u 0 + u 1) / u 3) / (-u 1 / u 3) := by
    rw [w498682]; field_simp
  have w187227 : v407895 D (1 / (-u 1 / u 3)) = -v407895 D (-u 1 / u 3) := by
    rw [one_div]; exact w217165.w569940 D w416294
  have w553680 : v407895 D (((u 0 + u 1) / u 3) / (-u 1 / u 3)) = v407895 D ((u 0 + u 1) / u 3) - v407895 D (-u 1 / u
      3) :=
    w217165.w521431 D w814361 w416294
  rw [w210182, w576473, w187227, w553680] at hY
  have w149482 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have hg := w441512 D hu.ne w149482 hs0
  have w137697 := w391839 w416294 hg hX hY
  have w747348 : w (w057948 D δ q u * (1 + ((u 0 + u 1) / u 3)) ^ 2) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 :=
      by
    rw [map_mul, map_pow, w655586, one_pow, mul_one]; exact w314287
  have w583709 : w ((-u 1 / u 3) ^ 2 * (w057948 D δ q (w023256 u) * (1 + ((u 0 + u 1) / u 3) / (-u 1 / u 3))
      ^ 2)) ^ 7 ≤
      w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have e : 1 + ((u 0 + u 1) / u 3) / (-u 1 / u 3) = -u 0 / u 1 := by
      field_simp; ring
    rw [map_mul, map_pow, w708880, one_pow, one_mul, map_mul, map_pow, e, neg_div, Valuation.map_neg,
      rat, one_pow, mul_one]
    exact N2
  have f1 := w024256 D frob w416294 w814361
  have w462446 : w (2 * (((u 0 + u 1) / u 3) ^ 2 * v489398 D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3))) ^ 7 ≤ w
      2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    refine le_trans (pow_le_pow_left₀ zero_le ?_ 7) (w972520 hM)
    rw [map_mul, map_mul, map_pow, mul_pow]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl f1)
  have hE := w894074 hG hu h2 w628094 frob w416294 w814361
  have w810668 : w (((u 0 + u 1) / u 3) ^ 2 * (v489398 D δ q (1 / (-u 1 / u 3)) (((u 0 + u 1) / u 3) / (-u
      1 / u 3)) + v489398 D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3) -
      v407895 D (-u 1 / u 3) ^ 2)) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    refine le_trans (pow_le_pow_left₀ zero_le ?_ 7) (w972520 hM)
    rw [map_mul, map_pow, mul_pow]
    calc w ((u 0 + u 1) / u 3) ^ 2 * w (v489398 D δ q (1 / (-u 1 / u 3)) (((u 0 + u 1) / u 3) / (-u 1
        / u 3)) + v489398 D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3) - v407895 D (-u 1 / u 3) ^ 2)
        ≤ w ((u 0 + u 1) / u 3) ^ 2 * (w 2 * max (w (w403562 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3))) (max
            (w (v407895 D (-u 1 / u 3))) (w (v407895 D ((u 0 + u 1) / u 3)))) ^ 2) :=
          mul_le_mul' le_rfl hE
      _ = _ := by ac_rfl
  have w623347 : w (2 * (((u 0 + u 1) / u 3) * v407895 D (-u 1 / u 3) * (((u 0 + u 1) / u 3) * v407895 D ((u 0 + u
      1) / u 3)))) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    rw [map_mul, map_mul, map_mul, wl]
    exact w976001 w709575 w617872 w342517
  have w465089 := w157941 (w157941 (w451899 (w451899 w747348 w583709)
    w462446) w810668) w623347
  rw [← w137697] at w465089
  simp only [map_mul, wl, w017406, w655586, mul_one, mul_pow] at w465089
  have e : w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 = w 2 ^ 7 * Θ ^ 4 * L ^ 7 * L ^ 7 := by
    rw [← pow_mul, mul_assoc (w 2 ^ 7 * Θ ^ 4), ← pow_add]
  rw [e, mul_comm (L ^ 7)] at w465089
  exact le_of_mul_le_mul_right w465089 (pow_pos (zero_lt_iff.2 w262360) 7)

theorem w255101 : w176095 → w200138 → w608355 fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, w439130.w559789.o153732 D (C.S y).w579066 u < w439130.w559789.f670928 D (C.S y).w579066 u ∧
      ∀ d, w439130.w559789.o153732 D ((C.S y).w d) u < w439130.w559789.f670928 D ((C.S y).w d) u) →
    ∀ L Θ, (∀ y, (C.S y).w579066 (lam D (w859662 (C.S y).w579066 u)) = L ∧
      ∀ d, (C.S y).w d (lam D (w859662 ((C.S y).w d) u)) = L) →
    (∀ y, w439130.w559789.w492462 D (C.S y).w579066 (C.S y).δ0 u = Θ ^ 28 * L ^ 98) →
    (∀ y, w439130.w165290.w582286 u (C.S y) L Θ) →
    ∀ y, w439130.w165290.w594461 u (C.S y) L Θ := by
  intro hG hQ K F _ _ _ _ _ D u w871936 w552858 B hB C hz L Θ w980278 w181890 hN y w890153
  obtain ⟨q0, w190203⟩ := (w217165.w415805 hG hQ K F D u w871936 w552858 B hB C y).1
  have w808111 := (w217165.w415805 hG hQ K F D u w871936 w552858 B hB C y).2 q0 w190203
  have w387345 : (C.S y).w579066 2 < 1 := by simpa using (C.S y).small
  obtain ⟨hL, w270582, hΘ, w248932, w650868, hO, -⟩ := hN y
  exact w696813 hG w871936 ⟨w387345, (C.S y).w121116, w190203, w808111.1, w808111.2, (hz y).1, (w980278 y).1, hL, w270582,
    w181890 y, hΘ, w248932, w650868⟩ hO w890153

end w975660

theorem w422528 : w182625 := by
  intro hG hQ K F _ _ _ _ _ D u w871936 w552858 B hB C x hx
  have hz := w975660.w951544 hG hQ K F D u w871936 w552858 B hB C x hx
  obtain ⟨L, hL, w270582, w980278⟩ := w975660.w429162 hG hQ w871936 w552858 hB C hz
  obtain ⟨Θ, hΘ, w248932, w650868, w181890⟩ :=
    w975660.w572363 hG hQ K F D u w871936 w552858 B hB C hz L hL w270582 w980278
  have hN : ∀ y, w439130.w165290.w582286 u (C.S y) L Θ := by
    intro y
    obtain ⟨q0, w190203⟩ := (w975660.w217165.w415805 hG hQ K F D u w871936 w552858 B hB C y).1
    have w808111 := (w975660.w217165.w415805 hG hQ K F D u w871936 w552858 B hB C y).2 q0 w190203
    have w387345 : (C.S y).w579066 2 < 1 := by simpa using (C.S y).small
    refine ⟨hL, w270582, hΘ, w248932, w650868, ?_, fun e => ?_⟩
    · exact w975660.w006808 hG w871936
        ⟨w387345, (C.S y).w121116, w190203, w808111.1, w808111.2, (hz y).1, (w980278 y).1, hL, w270582, w181890 y, hΘ, w248932, w650868⟩
    · have htwo := w975660.w217165.w793764 (C.S y) e
      have hBC := w975660.w217165.w819069 hG hQ K F D u w871936 w552858 B hB C y e
      have hBA := (w975660.w217165.w076096 hG hQ K F D u w871936 w552858 B hB C y e).1
      have w366273 : (C.S y).w e 2 < 1 := by rw [htwo]; exact w387345
      exact w975660.w006808 hG w871936
        ⟨w366273, (C.S y).ap e, C.frob y e, hBC.1, hBC.2, (hz y).2 e, (w980278 y).2 e, hL, w270582,
          hBA.trans (w181890 y), hΘ, w248932, w650868⟩
  exact ⟨L, Θ, fun y => ⟨hN y,
    w975660.w255101 hG hQ K F D u w871936 w552858 B hB C hz L Θ w980278 w181890 hN y⟩⟩

end w439130.w165290
