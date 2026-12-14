module
public import P.M89310
public import P.M62262
public import P.M62941

@[expose] public section

namespace w387988.w206840

open NumberField Module w439130.V.w618655

def w005269 (G : ℕ → ℕ) (k : ℕ) (P : (ℕ → ℕ) → Prop) : Prop :=
  ∀ j, k ≤ j → P (w128037 G j)

variable {G : ℕ → ℕ}

theorem w181423 (hG : w767388 G) {i j : ℕ} (hij : i < j) :
    Lift (w128037 G i) (w128037 G j) :=
  hG.w059522 i (hG.w991492 hij)

theorem w433184 (hG : w767388 G) (j b : ℕ) : G b ≤ w128037 G j b :=
  hG.w991492 (Nat.zero_le j) b

theorem w005269.v791119 (hG : w767388 G) (k : ℕ) {P : (ℕ → ℕ) → Prop}
    (h : ∀ G', Lift (w128037 G k) G' → P G') : w005269 G (k + 1) P :=
  fun _ hj => h _ (w181423 hG hj)

theorem w152943 (h₁ : w501340) (h₂ : w078351) (h₃ : w338904)
    (h₄ : w060590) {C : ℕ → ℕ → ℕ → ℕ → ℕ} (hC : w300303 C) :
    w005269 (w034933 C) 4 w300285 := by
  have hG := w705422 C
  have a₀ := w360225 hC (w433184 hG 0)
  have a₁ := h₁ _ _ (w181423 hG (by norm_num : 0 < 1)) a₀
  have a₂ := h₂ _ _ (w181423 hG (by norm_num : 1 < 2)) a₁
  have a₃ := h₃ _ _ (w181423 hG (by norm_num : 2 < 3)) a₂
  exact w005269.v791119 hG 3 fun _ h => h₄ _ _ h a₃

theorem w393134 (h₁ : w501340) (h₂ : w078351) (h₃ : w338904)
    (h₄ : w060590) (h₅ : w288734) (h₆ : w748571)
    (h₇ : w628072) {C : ℕ → ℕ → ℕ → ℕ → ℕ} (hC : w300303 C) :
    (w727275 (w693005 C) ∧ w302087 (w693005 C 2)) ∧
      w378613 (w693005 C) ∧
        w792980 (w693005 C) ∧ w110936 (w693005 C 3) :=
  have h := w152943 h₁ h₂ h₃ h₄ hC
  ⟨h₅ _ (h 5 (by norm_num)), h₆ _ (h 5 (by norm_num)),
    h₇ _ _ (w181423 (w705422 C) (by norm_num : 4 < 5)) (h 4 le_rfl)⟩

def w896125 (G : ℕ → ℕ) : Prop :=
  w819450 G ∧ w820417 G ∧ w995485 G ∧ w878810 G ∧ w891078 G ∧
    w016402 G ∧ w689394 G ∧ w068268 G

theorem w418701 (w875378 : w133961) (w408111 : w657313)
    (w364033 : w651457)
    (w298457 : w246625) (w587885 : w944590)
    (w816065 : w328014)
    (w162074 : w357917) (w626330 : w243638)
    (w184788 : w322523)
    (w613134 : w224610) (hG : w767388 G) : w005269 G 2 w896125 := by
  have l := w181423 hG (by norm_num : 0 < 1)
  refine w005269.v791119 hG 1 fun G' h => ?_
  have hc := w587885 _ _ h (w298457 _ _ l w408111)
  exact ⟨w298457 _ _ h w408111, hc.1, hc.2, w816065 _ _ h w875378
    w364033, w162074 _ _ h, w626330 _ _ h w875378
      (w162074 _ _ l),
    w184788 _ _ h (w162074 _ _ l), w613134 _ _ h⟩

theorem w281750 (w832668 : w124789) (w875378 : w133961)
    (w609508 : w658957)
    (hG : w767388 G) (hT : w005269 G 2 w896125) {F : Type} [Field F] [NumberField F] {g : ℕ}
    (hF : finrank ℚ F ≤ g) (hL : w755757 F (w128037 G 2) g) :
    w005269 G 3 fun G' => w682805 F G' g :=
  have h := hT 2 le_rfl
  w005269.v791119 hG 2 fun _ l => w609508 _ _ l w832668 w875378 h.2.2.2.2.2.1
    h.2.2.1 F g hF hL

def w199156 (G : ℕ → ℕ) : Prop := w934553 G ∧ w040307 G ∧ w483904 G

theorem w276888 (w178978 : w276216) (w664150 : w957452)
    (w613134 : w224610)
    (w573006 : w506783) (w842537 : w151628) (w322422 : w186849)
    (w985951 : w351838)
    (w303703 : w032136) (w665687 : w228631) (w046451 : w177874)
    (w146269 : w538452)
    (hG : w767388 G) (hT : w005269 (w126701 (w126701 G)) 2 w896125) :
    w005269 (w126701 (w126701 G)) 5 w199156 := by
  have w513829 := hG.w126701.w126701
  have hc : w068268 (w126701 G) := w613134 G _ (v383889.lift (i := 0) ⟨hG, fun _ => le_rfl⟩)
  have hi := w665687 (w126701 G) _ ⟨hG.w126701, w433184 w513829 4⟩ w573006 hc
  have a₃ := w842537 _ _ (w181423 w513829 (by norm_num : 2 < 3)) w573006
    (hT 2 le_rfl).1
  have a₄ := w322422 _ _ (w181423 w513829 (by norm_num : 3 < 4)) w664150 a₃
  obtain ⟨-, hb, hq, hd, -, -, hp, -⟩ := hT 4 (by norm_num)
  exact w005269.v791119 w513829 4 fun _ l =>
    ⟨w985951 _ _ l a₄ hp, w046451 _ _ l w178978 w303703 hi hd hb hq,
      w146269 _ _ l w178978 w303703 hi hd hb hq⟩

theorem w997260 (w832668 : w124789) (w875378 : w133961)
    (w609508 : w658957)
    (w208033 : w943430) (w276375 : w984758)
    (w509745 : w494692)
    (w842703 : w101216) (w335468 : w129079)
    (w325254 : w691722)
    (w463286 : w465275) {A : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hT : w005269 (w126701 (w126701 (w034933 A))) 2 w896125)
    (hO : w005269 (w126701 (w126701 (w034933 A))) 5 w199156)
    {F : Type} [Field F] [NumberField F] {g : ℕ} (hF : finrank ℚ F ≤ g)
    (hL : w755757 F (w128037 (w126701 (w126701 (w034933 A))) 2) g) :
    w927215 F g (w600840 A g) ∧ w509006 F g (w600840 A g) := by
  have w513829 := (w705422 A).w126701.w126701
  have hr := w335468 _ _ (w181423 w513829 (by norm_num : 3 < 5)) w832668 F g
    (w281750 w832668 w875378 w609508 w513829 hT hF hL 3 le_rfl)
  obtain ⟨he, hl, ho⟩ := hO 5 le_rfl
  have l := w181423 w513829 (by norm_num : 5 < 9)
  exact ⟨w325254 _ _ l w875378 w208033 w276375 he hl g F hF hr,
    w463286 _ _ l w875378 w208033 w509745 w842703 he
      hl ho g F hF hr⟩

theorem w714481 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (j b : ℕ) :
    w034933 A b ≤ w128037 (w126701 (w126701 (w034933 A))) j b :=
  have hG := w705422 A
  ((hG.w464388 b).trans (hG.w126701.w464388 b)).trans (w433184 hG.w126701.w126701 j b)

theorem w494057 (w907233 : w379277) (w875378 : w133961)
    (w852692 : w745541)
    (w958267 : w521176) (w783928 : w184508)
    (w602748 : w149098)
    (w153913 : w196385) (hG : w767388 G) (hR : w615954 (w128037 G 0)) :
    w005269 G 4 fun G' => w047073 G' ∧ w026869 G' := by
  have a₁ := w852692 _ _ (w181423 hG (by norm_num : 0 < 1)) w875378
    w907233 hR
  have a₂ := w958267 _ _ (w181423 hG (by norm_num : 1 < 2)) a₁
  have l := w181423 hG (by norm_num : 2 < 3)
  intro j hj
  exact ⟨w602748 _ _ (w181423 hG (by omega)) a₂,
    w153913 _ _ (w181423 hG hj) (w783928 _ _ l)
      (w602748 _ _ l a₂)⟩

theorem w294222 (w832668 : w124789)
    (w907233 : w379277)
    (w875378 : w133961) (w178978 : w276216) (w408111 : w657313)
    (w364033 : w651457)
    (w664150 : w957452) (w609508 : w658957) (w405705 : w066739)
    (w580958 : w157102)
    (w641905 : w300338) (w919966 : w986881)
    (w215735 : w439482)
    (w921497 : w430384) (w987300 : w435353)
    (w824325 : w749800)
    (w994831 : w078527) (w374920 : w562013)
    (w792839 : w140000)
    (w813092 : w677483) (w632051 : w616306)
    (hG : w767388 G)
    (hT : w005269 G 2 w896125)
    (hL : ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], w436496 g F →
      w755757 F (w128037 G 2) g) : w005269 G 8 w257888 := by
  have l₃ := w181423 hG (by norm_num : 3 < 4)
  have l₄ := w181423 hG (by norm_num : 4 < 5)
  have l₅ := w181423 hG (by norm_num : 5 < 6)
  have a₄ : w029234 (w128037 G 4) := fun g F _ _ hF =>
    w405705 _ _ l₃ w364033 F g
      (w281750 w832668 w875378 w609508 hG hT hF.1 (hL g F hF) 3 le_rfl)
  have a₅ := w215735 _ _ l₄ a₄ (w641905 _ _ l₃ w178978)
    (w919966 _ _ l₃ w580958 w664150)
  obtain ⟨-, -, hq, hd, -⟩ := hT 5 (by norm_num)
  have a₆ := w824325 _ _ l₅ w875378 (w921497 _ _ l₄ w408111) a₅
    (w987300 _ _ l₄ w664150 (hT 4 (by norm_num)).1) hd hq
  have a₇ := w813092 _ _ (w181423 hG (by norm_num : 6 < 7))
    (w374920 w907233) w792839
      (w994831 _ _ l₅ w907233) a₆
  exact w005269.v791119 hG 7 fun _ l => w632051 _ _ l a₇

theorem w942654 (w783928 : w184508)
    (w059739 : w391921)
    (w892840 : w528626) (w977686 : w848604)
    (w923401 : w156741)
    (w417045 : w981022) (hG : w767388 G)
    (hF : w005269 G 4 fun G' => w047073 G' ∧ w026869 G')
    (hC : w005269 G 8 w257888) :
    w740339 (w128037 G 12) ∧ w448471 (w128037 G 12) ∧
      w713028 (w128037 G 12) ∧ w652593 (w128037 G 12) := by
  have h₈ := hF 8 (by norm_num)
  have a₉ : w005269 G 9 w740339 := w005269.v791119 hG 8 fun _ l =>
    (w892840 _).2
    (w059739 _ _ l (w783928 _ _ (w181423 hG (by norm_num : 7 < 8))) h₈.1
      h₈.2 (hC 8 le_rfl))
  have a₁₀ : w005269 G 10 w448471 :=
    w005269.v791119 hG 9 fun _ l => w977686 _ _ l (a₉ 9 le_rfl)
  have l := w181423 hG (by norm_num : 10 < 12)
  exact ⟨a₉ 12 (by norm_num), a₁₀ 12 (by norm_num), w923401 _ _ l (a₁₀ 10 le_rfl),
    w417045 _ _ l (a₁₀ 10 le_rfl)⟩

end w387988.w206840
