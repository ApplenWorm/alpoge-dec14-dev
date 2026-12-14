module
public import P.M93284
public import P.M29024
public import P.M36513
public import P.M29110
public import P.M50030
public import P.M65132

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w264836
open w883580.Cone w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone.w954366

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)}

omit [W.IsDense] in
theorem w554275 {U : Set ℝ} (hUI : U ⊆ v383305 p) : w883580.v036057 p (w868153 U) = w868153 U := by
  funext μ
  by_cases hμ : μ ∈ U
  · simp [w883580.v036057, w868153, Set.indicator_of_mem (hUI hμ), Set.indicator_of_mem hμ]
  · by_cases hμ' : μ ∈ v383305 p
    · simp [w883580.v036057, w868153, Set.indicator_of_mem hμ', Set.indicator_of_notMem hμ]
    · simp [w883580.v036057, w868153, Set.indicator_of_notMem hμ', Set.indicator_of_notMem hμ]

theorem w908911 {γ : ℝ → ℝ≥0} (hm : Measurable γ) (hb : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) :
    w849085 n (w398937 n γ) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨fun i => ?_, ⟨B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [w398937]
    split_ifs
    exacts [hm, measurable_const]
  · simp only [w398937]
    split_ifs
    exacts [hB μ, zero_le]
  · simp only [w398937]
    split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · simp [w398937, show ¬i < n by omega]

omit [W.IsDense] in
theorem w493426 {v : OnePoint (ZMod p)} {L L' : w131897 → ZMod (p ^ n)} (hF : w999350 E₁ E₂ v L L') :
    w704569 L (v908891 E₁ E₂) ∧ w704569 L' (v908891 E₁ E₂) := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  constructor <;> intro ω ω' h <;> simp only [v908891, Prod.mk.injEq] at h <;> simp [v957874, Fin.sum_univ_two, h.1, h.2]

omit [W.IsDense] in
theorem w873373 {U : Set ℝ} (c : ℝ≥0) : w254600 p (c • w868153 U) = c * w254600 p (w868153 U) := by
  unfold w254600
  rw [← integral_const_mul]
  congr 1

theorem w029824 {Δ' : Type} {Z' : w131897 → Δ'} (hZ' : Loc Z') (c : ℝ≥0) {b e : ℕ → ℝ → ℝ≥0}
    (hb : w849085 n b) (he : w849085 n e) (hE : w369767 (v908891 E₁ E₂)) (w : OnePoint (ZMod p)) :
    0 ≤ w530770 (c • w851296 W Z') (w372404 S n b e E₁ E₂ w) := by
  have hl := (w418397 (p := p) hE w).1
  have hu : w406324 (w851296 W Z') := (w866599 hZ').w982659 hZ'
  have h1 := w828581 (c • w851296 W Z') (w255659 S n b (w339665 E₁ E₂ w)) (w255659 S n e (w734374 E₁ E₂ w))
  have h2 := w086207 S hb hl.v206528 hu
  have h3 := w086207 S he hl.snd hu
  rw [w044525] at h2 h3
  rw [w126598, w126598] at h1
  have hc : (0 : ℝ) ≤ c := c.2
  have : 0 ≤ (c : ℝ) * w530770 (w851296 W Z') (w255659 S n b (w339665 E₁ E₂ w)) +
      c * w530770 (w851296 W Z') (w255659 S n e (w734374 E₁ E₂ w)) := by positivity
  exact this.trans h1

theorem w365480 {M : w322504 (w702044 p)} (u : M.F) : (w628217.w220534 (w143928.v254319 (w702044 p) p) u).w106031 := by
  unfold w628217.w106031
  simp [w628217.w060490]

theorem w024945 (E : w131897 → ZMod (p ^ n)) : v040221 p n ∘ E = E := by
  funext ω
  simp [v040221]

theorem w413941 {a : ℕ → ℝ → ℝ≥0} {E : w131897 → ZMod (p ^ n)} (ha : w849085 n a) (hE : w369767 E) :
    v050344 E (w255659 S n a E) := by
  have h := (w761562 S ha le_rfl hE).1
  rwa [w024945] at h

theorem w704635 {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c)
    (hE : w369767 (v908891 E₁ E₂)) (v : OnePoint (ZMod p)) : v050344 (v908891 E₁ E₂) (w372404 S n a c E₁ E₂ v) := by
  have hl := (w418397 (p := p) hE v).1
  have h1 : w704569 (w339665 E₁ E₂ v) (v908891 E₁ E₂) := by
    intro ω ω' h
    simp only [v908891, Prod.mk.injEq] at h
    cases v with
    | infty => simp [w339665, h.2]
    | coe s => simp [w339665, h.1, h.2]
  have h2 : w704569 (w734374 (p := p) E₁ E₂ v) (v908891 E₁ E₂) := by
    intro ω ω' h
    simp only [v908891, Prod.mk.injEq] at h
    cases v with
    | infty => simp [w734374, h.1]
    | coe s => simp [w734374, h.2]
  exact (w140289 _).1.box _ ((w413941 S ha hl.v206528).mono h1) _ ((w413941 S hc hl.snd).mono h2)

theorem w507853 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {m : ℕ}
    (hm : m < n) (hE : w369767 (v908891 E₁ E₂)) {I J : Finset v642603} (hI : DependsOn (v908891 E₁ E₂) (I : Set v642603))
    (hIJ : Disjoint I J) (w : OnePoint (ZMod p)) :
    w560912.w746031 (w036615.top W (w036615.v114596 J)) (w036615.v480196 W (w036615.v114596 J))
      (w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ w) := by
  have hb := w145082 (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := w145082 (n := n) hW hU hUI (j := m) (by omega)
  apply w036615.w043260
  rw [w352282.w673262]
  exact ((w704635 S hb he hE w).w658189 hI).v187697 hIJ.symm

def w817971 (S : w911996 D) (n : ℕ) (N : Finset (OnePoint (ZMod p))) (U : Set ℝ) (m : ℕ)
    (E₁ E₂ : w131897 → ZMod (p ^ n)) (c : ℝ≥0) {M : ℕ} (Z : w131897 → Fin M → ZMod (p ^ n)) : w250134 p W.M :=
  (N.card : ℝ≥0)⁻¹ • w784561 N fun w =>
    w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ w ⊞₂ c • w851296 W Z

theorem w601111 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {m : ℕ}
    (hm : m < n) (hk : 3 ≤ N.card) (hE : w369767 (v908891 E₁ E₂)) (c : ℝ≥0) {I J : Finset v642603} {M : ℕ}
    {Z : w131897 → Fin M → ZMod (p ^ n)} (w479855 : w369767 Z) (w781847 : (w036615.v114596 J).Is Z) (hI : DependsOn (v908891 E₁ E₂) (I : Set v642603))
    (hIJ : Disjoint I J) :
    w817971 S n N U m E₁ E₂ c Z = w045069 S n N U m E₁ E₂ ⊞₂ w628217.w220534 _ (c • w851296 W Z) := by
  classical
  have w532320 : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  unfold w817971 w045069 w784561
  rw [← w781847.top (W := W)]
  rw [w230053 p (N.map (v343061 (K := w702044 p) p)) _ (w036615.w224517 (w036615.v114596 J))
    (fun v _ => w507853 S hW hU hUI hm hE hI hIJ _) (fun _ => c)]
  rw [w658576, Finset.sum_const, Finset.card_map, ← w628217.w591086, smul_smul, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ w532320, one_mul]



theorem w703127 {f : ℕ → ℝ → ℝ≥0} (θ : ℝ≥0) (hf : w849085 n f) : w849085 n (θ • f) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := hf
  refine ⟨fun i => (hm i).const_smul θ, ⟨θ * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  · simp [hz i hi]

theorem w312690 {f g : ℕ → ℝ → ℝ≥0} (hf : w849085 n f) (hg : w849085 n g) : w849085 n (f + g) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := hf
  obtain ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hg
  refine ⟨fun i => (hm i).add (hm' i), ⟨B + B', fun i μ => add_le_add (hB i μ) (hB' i μ)⟩,
    fun i μ => add_le_add (hd i μ) (hd' i μ), fun i hi => ?_⟩
  simp [hz i hi, hz' i hi]

omit [W.IsDense] in
theorem w558959 (c : ℝ≥0) {Γ : Type} [Fintype Γ] {Z : w131897 → Γ} (w512847 : w369767 Z) :
    v050344 Z (c • w851296 W Z) :=
  (w140289 Z).1.smul c _ (w401404.v062926 w512847)

theorem w072759 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {m : ℕ}
    (hm : m < n) (hE : w369767 (v908891 E₁ E₂)) (c : ℝ≥0) {M : ℕ} {Z : w131897 → Fin M → ZMod (p ^ n)}
    (hT : w369767 (v908891 (v908891 E₁ E₂) Z)) (s' : OnePoint (w702044 p)) :
    v050344 (v908891 (v908891 E₁ E₂) Z) ((w817971 S n N U m E₁ E₂ c Z).v892529 s') := by
  classical
  have w336062 : w369767 Z := (w250976.1 hT).2.1
  have hb := w145082 (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := w145082 (n := n) hW hU hUI (j := m) (by omega)
  have w224057 : w704569 (v908891 E₁ E₂) (v908891 (v908891 E₁ E₂) Z) := fun ω ω' h => congrArg Prod.fst h
  have w658307 : w704569 Z (v908891 (v908891 E₁ E₂) Z) := fun ω ω' h => congrArg Prod.snd h
  have hl : ∀ w, v050344 (v908891 (v908891 E₁ E₂) Z)
      (w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ w ⊞₂ c • w851296 W Z) := by
    intro w
    have w815067 := w418397 (p := p) hE w
    have h1 : w704569 (w339665 E₁ E₂ w) (v908891 (v908891 E₁ E₂) Z) := fun ω ω' h =>
      congrArg Prod.fst (w815067.2.1 ω ω' (w224057 ω ω' h))
    have h2 : w704569 (w734374 (p := p) E₁ E₂ w) (v908891 (v908891 E₁ E₂) Z) := fun ω ω' h =>
      congrArg Prod.snd (w815067.2.1 ω ω' (w224057 ω ω' h))
    have f1 := ((w005909 S hb).eqv.v062926 w815067.1.v206528).mono h1
    have f2 := ((w005909 S he).eqv.v062926 w815067.1.snd).mono h2
    have w207706 : v050344 (v908891 (v908891 E₁ E₂) Z) (c • w851296 W Z) :=
      ((w558959 c w336062)).mono w658307
    unfold w372404 w501155
    exact (w140289 _).1.box _ ((w140289 _).1.box _ f1 _ f2) _ w207706
  unfold w817971 w784561
  rw [w628217.w407761, w865830]
  exact (w140289 _).1.smul _ _ (w357961.w560388.w265864.w448632 (fun v _ => hl _) s')

theorem w658018 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {lo hi : ℝ}
    (w930454 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : w369767 (v908891 E₁ E₂))
    {v : OnePoint (ZMod p)} {L L' : w131897 → ZMod (p ^ n)} (hF : w999350 E₁ E₂ v L L') {t θ : ℝ≥0}
    (w373074 : (θ : ℝ) * hi = t) {Δ : Type} {T : w131897 → Δ} (hT : Loc T) (w420806 : w704569 L T) (w825367 : w704569 L' T)
    (η : w250134 p W.M) (hη : ∀ s', v050344 T (η.v892529 s')) :
    w628217.v748064 (v343061 (K := w702044 p) p v)
        (θ • w372404 S n (w287704 U m (N.card : ℝ≥0)⁻¹) (w352953 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v) η ≤
      w628217.v748064 (v343061 (K := w702044 p) p v) (t • w255659 S n (w398937 n (U.indicator 1)) L ⊞₂
        θ • w255659 S n (w352953 U m (N.card : ℝ≥0)⁻¹) L') η := by
  classical
  set ε : ℝ≥0 := (N.card : ℝ≥0)⁻¹ with w262948
  have w532320 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have w316566 : ε ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hε2 : ε ≤ 1 - ε := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sub w316566, w262948, NNReal.coe_inv, NNReal.coe_natCast]
    have : (N.card : ℝ)⁻¹ ≤ 1 / 3 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) w532320
    push_cast
    linarith
  have w386718 := w913061 hW hU hUI hm ε
  have w772245 := w280586 hW hU hUI hm w316566
  have hint : ∀ i, ∀ μ ∈ v383305 p, w352953 U m ε i μ ≤ w287704 U m ε i μ ∧
      w287704 U m ε (i + 1) μ ≤ w352953 U m ε i μ := by
    intro i μ _
    simp only [w287704, w352953]
    constructor <;> split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first
      | exact le_rfl
      | exact zero_le
      | omega
      | exact mul_le_mul_of_nonneg_right hε2 zero_le
      | exact mul_le_of_le_one_left zero_le tsub_le_self
  have w257914 := w999350.w291054 hE hF
  have hL : w369767 L := w369767.v206528 w257914
  have hL' : w369767 L' := w369767.snd w257914
  have w396579 : Indep L L' := w369767.v255836 w257914
  have w400513 : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := measurable_const.indicator hU
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ => by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have w465220 := w908911 (n := n) w400513 h1b
  have w822311 := w703127 θ w386718
  have w131012 := w703127 θ w772245
  have w371273 := w703127 t w465220
  have key : ∀ μ ∈ U, θ * μ.toNNReal ≤ t := by
    intro μ hμ
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, ← w373074]
    have w410829 := (w930454 hμ).2
    rcases le_total μ 0 with h | h
    · rw [Real.toNNReal_of_nonpos h]
      have : (0 : ℝ) ≤ θ * hi := by rw [w373074]; exact t.2
      simpa using this
    · rw [Real.coe_toNNReal _ h]
      exact mul_le_mul_of_nonneg_left w410829 θ.2
  have hle : ∀ i, ∀ μ ∈ v383305 p, (θ • w287704 U m ε) i μ ≤ (t • w398937 n (U.indicator 1)) i μ := by
    intro i μ _
    simp only [Pi.smul_apply, smul_eq_mul, w287704, w398937]
    by_cases hμ : μ ∈ U
    · have hg : w868153 U μ = μ.toNNReal := Set.indicator_of_mem hμ _
      have hk' := key μ hμ
      split_ifs with h1 h2 h3 h4
      · simp only [hg, Set.indicator_of_mem hμ, Pi.one_apply, mul_one]; exact hk'
      · omega
      · simp only [Pi.smul_apply, smul_eq_mul, hg, Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
        calc θ * ((1 - ε) * μ.toNNReal) ≤ θ * μ.toNNReal :=
              mul_le_mul_of_nonneg_left (mul_le_of_le_one_left zero_le tsub_le_self) zero_le
          _ ≤ t := hk'
      · omega
      · simp
      · simp
    · have hg : w868153 U μ = 0 := Set.indicator_of_notMem hμ _
      split_ifs <;> simp [hg]
  have hxR : w762319 fun E => w255659 S n (θ • w287704 U m ε) E ⊞₂ w255659 S n (t • w398937 n (U.indicator 1)) E := by
    refine w762319.mk (Eqv.box (w005909 S w822311).eqv (w005909 S w371273).eqv) fun E hE => ?_
    rw [← w890105 S w822311 w371273 hE]
    exact (w005909 S (w312690 w822311 w371273)).w252960 E hE
  rw [w685585 S w386718 w772245 hint hE hF, w658576, ← w524991 S w386718 θ hL, ← w524991 S w772245 θ hL',
    ← w524991 S w465220 t hL]
  exact w882649 η _ hT hη hL w396579 w420806 w825367 (w005909 S w822311) (w005909 S w371273) hxR (w299219 S w822311 w371273 hle)
    (w299219 S w371273 w371273 fun _ _ _ => le_rfl) ((w005909 S w131012).w252960 L' hL') ((w005909 S w131012).eqv.v062926 hL')

theorem w822568 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {m : ℕ}
    (hm : m < n) (hk : 3 ≤ N.card) (hE : w369767 (v908891 E₁ E₂)) {v : OnePoint (ZMod p)} (w573381 : v ∉ N)
    {L L' : w131897 → ZMod (p ^ n)} (hF : w999350 E₁ E₂ v L L') (c t : ℝ≥0) {I J : Finset v642603} {M : ℕ}
    {Z : w131897 → Fin M → ZMod (p ^ n)} (w336062 : w369767 Z) (w781847 : (w036615.v114596 J).Is Z)
    (hI : DependsOn (v908891 E₁ E₂) (I : Set v642603)) (hIJ : Disjoint I J) :
    w628217.v748064 (v343061 (K := w702044 p) p v) (t • w255659 S n (w398937 n (U.indicator 1)) L) (w817971 S n N U m E₁ E₂ c Z) ≤
      w628217.v748064 (v343061 (K := w702044 p) p v) (t • w255659 S n (w398937 n (U.indicator 1)) L) (w045069 S n N U m E₁ E₂) := by
  classical
  have w532320 : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  set B := w036615.v114596 J with w332491
  set x := t • w255659 S n (w398937 n (U.indicator 1)) L with w099048
  set ξ := w045069 S n N U m E₁ E₂ with w705032
  have hF' : w817971 S n N U m E₁ E₂ c Z = ξ ⊞₂ w628217.w220534 _ (c • w036615.top W B) := by
    rw [w601111 S hW hU hUI hm hk hE c w336062 w781847 hI hIJ, w781847.top (W := W)]
  have w554030 : ξ = w817971 S n N U m E₁ E₂ c Z ⊞₂ w628217.w220534 _ (c • w036615.v480196 W B) := by
    have w825371 := w036615.w224517 (W := W) B
    have w028350 := fun w => w507853 S hW hU hUI hm hE hI hIJ (J := J) w
    have w833458 : ∀ w, w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ w =
        (w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ w ⊞₂ c • w036615.top W B) ⊞₂
          c • w036615.v480196 W B := fun w =>
      ((w825371.smul c).w527326 (w825371.w305559 (w028350 w) c)).symm
    have w676876 : ∀ w, w560912.w746031 (w036615.v480196 W B) (w036615.top W B)
        (w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ w ⊞₂ c • w036615.top W B) := fun w =>
      (w825371.w867545 (w028350 w) (w825371.w426290 w825371.w472739 c)).symm
    rw [w705032]
    unfold w817971 w045069 w784561
    rw [← w781847.top (W := W)]
    conv_lhs => rw [show (fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂
        (Function.invFun (v343061 (K := w702044 p) p) v)) = fun v =>
        (w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ (Function.invFun (v343061 (K := w702044 p) p) v) ⊞₂
          c • w036615.top W B) ⊞₂ (fun _ => c) v • w036615.v480196 W B from funext fun v => w833458 _]
    rw [w230053 p (N.map (v343061 (K := w702044 p) p)) _ w825371.symm (fun v _ => w676876 _) (fun _ => c)]
    rw [w658576, Finset.sum_const, Finset.card_map, ← w628217.w591086, smul_smul, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ w532320, one_mul]
  have hfin : ξ.w106031 := w050858 S hW hU hUI hm hk hE
  have w243387 : (w817971 S n N U m E₁ E₂ c Z).w106031 := by
    rw [hF']
    exact hfin.box (w365480 _)
  have hD := w904492.w628217.w661804 {v343061 (K := w702044 p) p v} (fun _ => x) w243387 (w365480 (c • w036615.v480196 W B))
  rw [← w554030] at hD
  have hD0 := w904492.w628217.w661804 (∅ : Finset (OnePoint (w702044 p))) (fun _ => x) hfin (w365480 (c • w036615.top W B))
  rw [← hF'] at hD0
  rw [w628217.w915378] at hD hD0
  unfold w628217.w943908 at hD hD0
  simp at hD hD0
  have w251804 : DependsOn L (I : Set v642603) := by
    obtain ⟨g, hg, rfl, rfl, -⟩ := hF
    intro ω ω' h
    have h2 := hI h
    simp only [v908891, Prod.mk.injEq] at h2
    simp [v957874, Fin.sum_univ_two, h2.1, h2.2]
  have hL : w369767 L := w369767.v206528 (w999350.w291054 hE hF)
  have w400513 : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := measurable_const.indicator hU
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ => by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have hx := w908911 (n := n) w400513 h1b
  have hoff : w117804 W J (w255659 S n (w398937 n (U.indicator 1)) L) :=
    ((w413941 S hx hL).w658189 w251804).v187697 hIJ.symm
  have hon : w964890 J (w036615.v480196 W B) := w352282.w078698.1 (w036615.w208856 (W := W) B).2
  have h0 : w530770 (w036615.v480196 W B) (w255659 S n (w398937 n (U.indicator 1)) L) = 0 :=
    w540557 (w036615.w252960 (W := W) B).2 hon hoff
  have hip : w530770 x (c • w036615.v480196 W B) = 0 := by
    rw [w099048, w659468, w126598, w044525, h0]
    simp
  linarith

end w883580.w264836
