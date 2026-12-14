module
public import P.M54281

@[expose] public section

namespace w439130.v262029.v131027

open w387988 Matrix
open scoped MatrixGroups

namespace w034222

variable {p : ℕ} [Fact p.Prime]

private def w008360 (m : ℕ) : ℕ := 2 ^ m

private theorem w968536 (n m : ℕ) (hn : n ≠ 0) (hm : 8 * n ≤ m) : (144 + 1) ^ n < w008360 m := by
  have h1 : (144 + 1) ^ n < (2 ^ 8) ^ n := Nat.pow_lt_pow_left (by norm_num) hn
  rw [← pow_mul] at h1
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hm)

private theorem w457264 (m : ℕ) (hm : 2 ^ 147 ≤ m) :
    2 < w008360 m ∧ 10 ^ 4 ≤ w008360 m ∧ (144 + 1) ^ 2 ^ 144 < w008360 m := by
  have w428469 : 14 ≤ m := le_trans (by norm_num) hm
  have w800715 : 2 ^ 14 ≤ w008360 m := Nat.pow_le_pow_right (by norm_num) w428469
  refine ⟨lt_of_lt_of_le (by norm_num) w800715, le_trans (by norm_num) w800715, ?_⟩
  exact w968536 (2 ^ 144) m (pow_pos (by norm_num) _).ne' (le_trans (by norm_num) hm)

omit [Fact p.Prime] in
theorem w050556 (hp : w336002 ≤ p) :
    p ≠ 2 ∧ 10 ^ 4 ≤ p ∧ (144 + 1) ^ 2 ^ 144 < p := by
  have hT : w336002 = w008360 (2 ^ 160) := rfl
  rw [hT] at hp
  obtain ⟨h2, h4, hR⟩ := w457264 (2 ^ 160) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  exact ⟨(lt_of_lt_of_le h2 hp).ne', h4.trans hp, lt_of_lt_of_le hR hp⟩

theorem w224434 (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  have hle := Nat.le_of_dvd (by norm_num) h'
  have w112245 := (Fact.out : p.Prime).two_le
  omega

theorem w611499 (x₀ u w : Fin 3 → ZMod p) (s t : ZMod p) :
    (x₀ + s • u + t • w) ⬝ᵥ (x₀ + s • u + t • w) =
      x₀ ⬝ᵥ x₀ + 2 * s * (x₀ ⬝ᵥ u) + 2 * t * (x₀ ⬝ᵥ w) + s ^ 2 * (u ⬝ᵥ u)
        + 2 * s * t * (u ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ w) := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm u x₀, dotProduct_comm w x₀, dotProduct_comm w u]
  ring

theorem w774614 (x₀ u w v : Fin 3 → ZMod p) (s t : ZMod p) :
    (x₀ + s • u + t • w) ⬝ᵥ v = x₀ ⬝ᵥ v + s * (u ⬝ᵥ v) + t * (w ⬝ᵥ v) := by
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]

theorem w628827 (hp : 10 ^ 4 ≤ p) (Z : Finset (Fin 3 → ZMod p)) (w512847 : Z.card ≤ 200)
    (u : Fin 3 → ZMod p) : ∃ B : ZMod p, B ≠ 0 ∧ ∀ z ∈ Z, z ⬝ᵥ u ≠ B := by
  obtain ⟨B, hB⟩ : ∃ B : ZMod p, B ∉ insert 0 (Z.image fun z => z ⬝ᵥ u) := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset (ZMod p)) ⊆ insert 0 (Z.image fun z => z ⬝ᵥ u) :=
      fun B _ => h B
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_univ, ZMod.card] at hcard
    have w627888 := (Finset.card_insert_le (0 : ZMod p) (Z.image fun z => z ⬝ᵥ u)).trans
      (Nat.succ_le_succ (Finset.card_image_le.trans w512847))
    omega
  rw [Finset.mem_insert, Finset.mem_image, not_or] at hB
  refine ⟨B, hB.1, fun z hz w552476 => hB.2 ⟨z, hz, w552476⟩⟩

theorem w363092 (u : Fin 3 → ZMod p) (hu : u ≠ 0) (B : ZMod p) :
    ∃ x₀ : Fin 3 → ZMod p, x₀ ⬝ᵥ u = B := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  refine ⟨(B / u i) • Pi.single i 1, ?_⟩
  rw [smul_dotProduct, single_one_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hi]

def w514790 (B : ZMod p) (u : Fin 3 → ZMod p) (i : SL(2, ZMod p) × (Fin 3 → ZMod p)) :
    ZMod p :=
  2 * B * (i.1 0 0 / i.1 1 0) - 2 * (i.1 1 0)⁻¹ * (u ⬝ᵥ i.2)

def w968846 (w : Fin 3 → ZMod p) (i : SL(2, ZMod p) × (Fin 3 → ZMod p)) : ZMod p :=
  i.1 0 0 / i.1 1 0 * (w ⬝ᵥ w)

def w177779 (x₀ w : Fin 3 → ZMod p) (i : SL(2, ZMod p) × (Fin 3 → ZMod p)) : ZMod p :=
  2 * (i.1 0 0 / i.1 1 0) * (x₀ ⬝ᵥ w) - 2 * (i.1 1 0)⁻¹ * (w ⬝ᵥ i.2)

def w979266 (x₀ : Fin 3 → ZMod p) (i : SL(2, ZMod p) × (Fin 3 → ZMod p)) : ZMod p :=
  i.1 0 0 / i.1 1 0 * (x₀ ⬝ᵥ x₀) - 2 * (i.1 1 0)⁻¹ * (x₀ ⬝ᵥ i.2)

theorem w024452 (g : SL(2, ZMod p)) (x₀ u w v : Fin 3 → ZMod p) (B s t : ZMod p)
    (w391890 : u ⬝ᵥ u = 0) (huw : u ⬝ᵥ w = 0) (hB : x₀ ⬝ᵥ u = B) :
    (g 0 0 * ((x₀ + s • u + t • w) ⬝ᵥ (x₀ + s • u + t • w))
        - 2 * ((x₀ + s • u + t • w) ⬝ᵥ v)) / g 1 0 =
      w979266 x₀ (g, v) + (w514790 B u (g, v) * s + w968846 w (g, v) * t ^ 2
        + w177779 x₀ w (g, v) * t) := by
  rw [w611499, w774614, w391890, huw, hB]
  simp only [w979266, w514790, w968846, w177779]
  ring

theorem w142307 (w876472 : w213136) (hp2 : p ≠ 2)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (w592256 : J.trace = 0) (w557112 : J.det ≠ 0) (w513829 : J 1 0 ≠ 0)
    (s : Finset SL(2, ZMod p)) (hs : s ⊆ w808351 J) (w659897 : ∀ g ∈ s, g 1 0 ≠ 0)
    (V : Finset (Fin 3 → ZMod p)) (hV : V.card ≤ 36) (B : ZMod p) (hB : B ≠ 0)
    (u : Fin 3 → ZMod p) (z : ZMod p) :
    ((s ×ˢ V).filter fun i => w514790 B u i = z).card ≤ 144 := by
  have hper : ∀ v ∈ V, (s.filter fun g => w514790 B u (g, v) = z).card ≤ 4 := by
    intro v _
    refine le_trans (Finset.card_le_card ?_)
      (w876472 p hp2 J w592256 w557112 w513829 (2 * B) (-(2 * (u ⬝ᵥ v))) z
        (Or.inl (mul_ne_zero (w224434 hp2) hB)))
    intro g hg
    rw [Finset.mem_filter] at hg ⊢
    refine ⟨hs hg.1, ?_⟩
    have w754179 := w659897 g hg.1
    rw [← hg.2]
    simp only [w514790]
    field_simp
    ring
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  calc ∑ v ∈ V, ∑ g ∈ s, (if w514790 B u (g, v) = z then 1 else 0)
      ≤ ∑ _v ∈ V, 4 := by
        refine Finset.sum_le_sum fun v w573381 => ?_
        rw [← Finset.card_filter]
        exact hper v w573381
    _ ≤ 144 := by
        rw [Finset.sum_const, smul_eq_mul]
        omega

theorem v496873 (w938347 : w302291) (hp2 : p ≠ 2)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (w592256 : J.trace = 0) (w557112 : J.det ≠ 0)
    (s : Finset SL(2, ZMod p)) (hs : s ⊆ w808351 J)
    (hsg : ∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s) (V : Finset (Fin 3 → ZMod p)) (ν : ZMod p) (hν : ν ≠ 0)
    (hV : ∀ v ∈ V, v ⬝ᵥ v = ν) (x₀ u w : Fin 3 → ZMod p) (B : ZMod p) (hww : w ⬝ᵥ w ≠ 0)
    (w118788 : ∀ y : Fin 3 → ZMod p, y ⬝ᵥ u = 0 → y ⬝ᵥ w = 0 → ∃ l : ZMod p, y = l • u)
    (w477261 : ∀ v ∈ V, ∀ v' ∈ V, ∀ a b : ZMod p, u ≠ a • v + b • v') :
    ∀ i ∈ s ×ˢ V, ∀ j ∈ s ×ˢ V, w514790 B u i = w514790 B u j →
      w968846 w i = w968846 w j → w177779 x₀ w i = w177779 x₀ w j → i = j := by
  rintro ⟨g, v⟩ hi ⟨g', v'⟩ hj hf ha hb
  rw [Finset.mem_product] at hi hj
  simp only [w514790, w968846, w177779] at hf ha hb
  have h2 := w224434 hp2
  have hα : g 0 0 / g 1 0 = g' 0 0 / g' 1 0 := mul_right_cancel₀ hww ha
  rw [hα] at hf hb
  have hfu : (g 1 0)⁻¹ * (u ⬝ᵥ v) = (g' 1 0)⁻¹ * (u ⬝ᵥ v') := by
    have : 2 * ((g 1 0)⁻¹ * (u ⬝ᵥ v)) = 2 * ((g' 1 0)⁻¹ * (u ⬝ᵥ v')) := by
      linear_combination -hf
    exact mul_left_cancel₀ h2 this
  have hbw : (g 1 0)⁻¹ * (w ⬝ᵥ v) = (g' 1 0)⁻¹ * (w ⬝ᵥ v') := by
    have : 2 * ((g 1 0)⁻¹ * (w ⬝ᵥ v)) = 2 * ((g' 1 0)⁻¹ * (w ⬝ᵥ v')) := by
      linear_combination -hb
    exact mul_left_cancel₀ h2 this
  obtain ⟨l, hl⟩ := w118788 ((g 1 0)⁻¹ • v - (g' 1 0)⁻¹ • v')
    (by rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        dotProduct_comm v, dotProduct_comm v', hfu, sub_self])
    (by rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        dotProduct_comm v, dotProduct_comm v', hbw, sub_self])
  have w920957 : (g 1 0)⁻¹ • v = (g' 1 0)⁻¹ • v' := by
    by_cases w308160 : l = 0
    · rw [w308160, zero_smul, sub_eq_zero] at hl
      exact hl
    · exfalso
      refine w477261 v hi.2 v' hj.2 (l⁻¹ * (g 1 0)⁻¹) (-(l⁻¹ * (g' 1 0)⁻¹)) ?_
      funext k
      have hk := congrFun hl k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hk ⊢
      field_simp
      linear_combination -hk
  have w220412 : v ⬝ᵥ v ≠ 0 := by rw [hV v hi.2]; exact hν
  have w467951 : v' ⬝ᵥ v' = v ⬝ᵥ v := by rw [hV v hi.2, hV v' hj.2]
  rcases w938347 p hp2 J w592256 w557112 g (hs hi.1) g' (hs hj.1) v v' w220412 w467951 (hsg g hi.1).1
      (hsg g' hj.1).1 hα w920957 with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
  · rfl
  · exact absurd hj.1 (hsg g hi.1).2

theorem w215637 {K : Type} [Field K] (ψ : AddChar (ZMod p) K) (a : ZMod p) : ψ a ≠ 0 := by
  intro h
  have h' := ψ.map_add_eq_mul a (-a)
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at h'
  exact one_ne_zero h'

end w034222

open w034222 in
theorem w076904 : w034222 := by
  intro w876472 w760459 w938347 w333185 p _ K _ ψ J s V Z ν c hψ hp w592256 w557112 w513829 hs hsne hsg w536982
    w599953 hν hV w512847 hc
  obtain ⟨hp2, w431311, w718960⟩ := w050556 hp
  obtain ⟨u, w, hu0, w391890, huw, hww, w118788, w477261⟩ := w760459 p w431311 V w599953
  obtain ⟨B, hB0, w182151⟩ := w628827 w431311 Z w512847 u
  obtain ⟨x₀, hx₀⟩ := w363092 u hu0 B
  by_contra hcon
  push Not at hcon
  have w579418 := w333185 p K ψ (SL(2, ZMod p) × (Fin 3 → ZMod p)) (s ×ˢ V) (w514790 B u)
    (w968846 w) (w177779 x₀ w) (fun i => c i.1 i.2 * ψ (w979266 x₀ i)) 144 hψ w718960
    (v496873 w938347 hp2 J w592256 w557112 s hs hsg V ν hν hV x₀ u w B hww w118788 w477261)
    (w142307 w876472 hp2 J w592256 w557112 w513829 s hs (fun g hg => (hsg g hg).1) V w599953 B hB0 u)
    (by
      intro σ τ
      have hx : x₀ + σ • u + τ • w ∉ Z := by
        intro w859824
        refine w182151 _ w859824 ?_
        rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, hx₀,
          dotProduct_comm w u, w391890, huw, smul_zero, smul_zero, add_zero, add_zero]
      rw [← hcon _ hx, Finset.sum_product]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun v _ => ?_
      rw [w024452 g x₀ u w v B σ τ w391890 huw hx₀, ψ.map_add_eq_mul (w979266 x₀ (g, v))]
      dsimp only
      ring)
  obtain ⟨g, hg⟩ := hsne
  obtain ⟨v, w573381⟩ := w536982
  have h0 := w579418 (g, v) (Finset.mem_product.mpr ⟨hg, w573381⟩)
  exact mul_ne_zero (hc g hg v w573381) (w215637 ψ _) h0

end w439130.v262029.v131027
