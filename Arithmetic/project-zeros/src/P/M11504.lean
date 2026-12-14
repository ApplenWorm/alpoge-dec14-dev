module
public import P.M95040
public import P.M35359
public import P.M12603
import P.M22769
import P.M40200
import P.M80197
import P.M76112
import P.M70276
import P.M57946
import all P.M05596
import all P.M38226
@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w080701

def w262536 (η : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, (v579514 η l ^ 2 - lo η l ^ 2) / 2
def w207313 (η : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, (v579514 η l - lo η l)

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def w071719 (𝒥 : w090445 W n η Λ) : Prop :=
  Λ.Nonempty → (∀ l ∈ Λ, w247121 η l ⊆ v383305 p) → ∀ lam : ℝ≥0, (∀ l ∈ Λ, v579514 η l ≤ lam) →
    ∃ ζ : w075803.w745122 W n,
    w075803.w216828 ζ (w262536 η Λ) (w207313 η Λ) lam ∧ v307400 ζ (w262536 η Λ) ∧
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n))
      (a : σ × Fin n → ℝ≥0),
      w369767 (fun ω α => E α ω) →
      dist (ζ E a) (w075803.w158275 𝒥 E a) ^ 2 ≤
        n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * v489123 η))

theorem w303233 [W.IsDense] {D : v873289 W} {l : ℝ} (h : w080701.w478944 p η l)
    (L : w057328 D η l) (n : ℕ) :
    ∃ T : v501792 D n η l, ∀ j, T.G j = (L.G j).up n :=
  w502244.w180387 h L n

private def w643579 (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, w247121 η l

private theorem w685911 : IsOpen (w643579 η Λ) :=
  isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem w575568 {l : ℝ} (h : w080701.w478944 p η l) :
    0 < (v579514 η l ^ 2 - lo η l ^ 2) / 2 := by
  have w702372 : (0 : ℝ) < l := by linarith [h.v596482]
  rw [v579514, lo]; nlinarith [mul_pos (mul_pos w702372 w702372) h.w512593, sq_nonneg (l * η)]

omit [NeZero p] in
private theorem w046730 (h : w695525.w733118 p η Λ) (w713276 : Λ.Nonempty)
    (hI : ∀ l ∈ Λ, w247121 η l ⊆ v383305 p) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, v579514 η l ≤ lam) :
    v364617 p (w868153 (w643579 η Λ)) lam := by
  refine ⟨w018765 w685911.measurableSet (Set.iUnion₂_subset hI), fun μ => ?_, ?_⟩
  · by_cases hμ : μ ∈ w643579 η Λ
    · obtain ⟨l, hl', w353163⟩ := Set.mem_iUnion₂.1 hμ
      rw [w868153, Set.indicator_of_mem hμ, Real.toNNReal_le_iff_le_coe]
      exact w353163.2.le.trans (hl l hl')
    · rw [w868153, Set.indicator_of_notMem hμ]; exact zero_le
  · have k : w025060 p (w868153 (w643579 η Λ)) (w868153 (w643579 η Λ)) = _ := (w311936 h hl).1
    rw [k]
    exact Finset.sum_pos (fun l hl' => w575568 (h.par l hl')) w713276

open Classical in
private theorem w558384 [W.IsDense] {D : v873289 W} (S : w911996 D)
    (h : w695525.w733118 p η Λ) (L : ∀ l : Λ, w057328 D η l) (𝒥 : w090445 W n η Λ)
    (e : ∀ (l : Λ) (j : Fin n) E, w369767 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
        ((L l).G (j + 1)).up n E) :
    w071719 𝒥 := by
  intro w713276 hI lam hl
  have ok := w046730 h w713276 hI hl
  obtain ⟨k, k₁, w451517⟩ := w311936 h hl
  refine ⟨S.v248192 (w868153 (w643579 η Λ)) n, by rw [w262536, w207313, ← k, ← k₁]; exact S.w870895 ok.pf ok.le,
    by rw [w262536, ← k]; exact S.exact w685911 (Set.iUnion₂_subset hI) ok n, fun E a hE => ?_⟩
  rw [S.w280015 hI 𝒥 (fun l j E hE => (e l j E hE).trans (S.link η l (h.par l l.2) (hI l l.2)
    (L l) (j + 1) _ (w551233.w185481 (Nat.succ_le_of_lt j.2) hE)).symm) hE a]
  exact (S.w343521 ok.pf (w727035.v078602 fun l hl => (w516697 (hI l hl)).smul _) hE a).trans
    (mul_le_mul_of_nonneg_left w451517 (by positivity))

private theorem w071719.v133105 (c : Core W) {𝒥 : w090445 c.W' n η Λ} (h : w071719 𝒥)
    {w864376 : w090445 W n η Λ}
    (e : ∀ {σ : Type} [Fintype σ] (E : σ → w131897 → ZMod (p ^ n)) a,
      w864376.comb E a = c.v133105 (𝒥.comb E a)) :
    w071719 w864376 := by
  intro w713276 hI lam hl
  obtain ⟨ζ, hz, hx, hd⟩ := h w713276 hI lam hl
  refine ⟨w843581 c ζ, w097463 c hz, v307400.v133105 c hx, fun E a hE => ?_⟩
  rw [w075803.w158275, e]
  exact (c.w188693.dist_eq _ _).symm ▸ hd E a hE

open Classical in
theorem w465671 (W : w630197 p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (h0 : 0 < η)
    (h4 : η < 1 / 4) (hl : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p)
    (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → v579514 η l ≤ lo η l') (hp : 7 ≤ p) :
    ∃ 𝒥 : w090445 W n η Λ, (𝒥.w576916 ∧ w071719 𝒥) ∧ ∀ l : Λ, ∃ S : w379801 W n l η,
      ∀ (j : Fin n) E, w369767 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
        S.v133105 (S.T.G (j + 1) E) := by
  obtain ⟨c⟩ := w483252 (w682168 p) W
  obtain ⟨D⟩ := w480219 (W := c.W')
  obtain ⟨S⟩ := w187355 D hp
  have par : ∀ l ∈ Λ, w080701.w478944 p η l := fun l hl' =>
    w080701.w478944.w594645 hp h0 h4 (hl l hl').1 (hl l hl').2
  let L : ∀ l : Λ, w057328 D η l := fun l => (w481693 (par l l.2)).some
  choose T hT using fun l : Λ => w303233 (par l l.2) (L l) n
  obtain ⟨𝒥, w297015, unit⟩ := w362210 par hd T hp ⟨h0, h4⟩
  obtain ⟨w864376, w614393, he⟩ := c.w140537 𝒥 w297015
  refine ⟨w864376, ⟨w614393, w071719.v133105 c (w558384 S ⟨par, hd⟩ L 𝒥
    fun l j E hE => (unit l j E hE).trans (by rw [hT l])) he⟩, fun l => ?_⟩
  let site : w379801 W n l η :=
    { W := c.W'
      φ := c.φ
      w553964 := c.w553964 Unit
      w436187 := c.g
      w064779 := c.F
      T := w719260 (T l) (par l l.2) }
  refine ⟨site, fun j E hE => ?_⟩
  rw [he]
  exact congrArg c.v133105 (unit l j E hE)

end Prime

theorem w472999 {A : v746865} (d : v622112 A) {C} (h : d.w339979 C) :
    w212418 d fun p _ _ _ 𝒥 => w071719 (p := p) 𝒥 := by
  intro n C₀ C₁ h₀
  obtain ⟨c, hc⟩ := w234926 (n := n) h h₀ C₁
  obtain ⟨b₀, hb⟩ := w138294 (hc.and ((w537993 n (by omega : 1 ≤ C₀)).and (w687751 2 1)))
  refine ⟨max b₀ 2, fun b hb' => ⟨max (b * c) (10 * ((n + 4) * C₀ + 21)), ?_⟩⟩
  filter_upwards [hb b (le_of_max_le_left hb'), eventually_ge_atTop 7,
    Real.tendsto_log_atTop.eventually_ge_atTop 3] with J w513829 w042829 w280941 Λ hΛ hdisj
  set η := (Real.log J)⁻¹ ^ 2 with hη
  have w583709 : 2 ≤ b := le_of_max_le_right hb'
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have w320867 : 9 ≤ Real.log J ^ b := le_trans (by nlinarith) (pow_le_pow_right₀ (by linarith) w583709)
  have w173977 : η < 1 / 4 := by
    rw [hη, inv_pow]; exact inv_lt_of_inv_lt₀ (by norm_num) (by norm_num; nlinarith)
  have w667311 : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ J := fun l hl => by
    have := (w513829 l (hΛ l hl).1 (hΛ l hl).2).2.2
    rw [pow_one] at this
    exact ⟨by linarith [(hΛ l hl).1], this⟩
  have ex := fun (p : Nat.Primes) (hp : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    w465671 (A.res p) n η Λ (by positivity) w173977
      (fun l hl => ⟨(w667311 l hl).1, (w667311 l hl).2.trans (hJC.trans hp)⟩) hdisj
      (by exact_mod_cast (show (7 : ℝ) ≤ (p : ℕ) by linarith))
  choose 𝒥 w117811 site w644256 using ex
  refine ⟨𝒥, fun p h h' => w117811 p h h', fun l j z L hz hz' hL => ?_⟩
  have P := w513829 l (hΛ l l.2).1 (hΛ l l.2).2
  let 𝒮 : w889322 A n C₀ ⟨J, l⟩ := fun q => site q.1 q.2.1 q.2.2 l
  have w976504 : 10 * Sc.w637976 ⟨J, l⟩ n C₀ ≤ z := by
    have h4 : Sc.w637976 ⟨J, l⟩ n C₀ ≤ ((n + 4) * C₀ + 21) * Real.log J := P.2.1.2.1
    have := mul_le_mul_of_nonneg_right (show (10 * ((n + 4) * C₀ + 21) : ℝ) ≤
      (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) by exact_mod_cast le_max_right _ _)
      (show 0 ≤ Real.log J by linarith)
    linarith
  obtain ⟨y, hy, hlift⟩ := P.1 j 𝒮 z w976504 hz' L hL
  obtain ⟨w757149, hcard, w926297⟩ := hlift
  have w308160 : 0 ≤ (l : ℝ) := by linarith [(hΛ l l.2).1]
  refine ⟨y, w757149, hy.fin, hy.mean, ?_, ?_, ?_, hcard, fun p h h' hp E I hE w653040 w251804 hpr => ?_⟩
  · exact hy.range.2 _ (by simp only [Sc.t]; linarith)
  · exact (hy.range.mono (show (⟨J, l⟩ : Sc).t + 1 ≤ Real.log J + 2 by
      simp only [Sc.t]; linarith)).1
  · refine hy.ht.trans ?_
    have e : Sc.v739766 ⟨J, l⟩ * (((j : ℕ) + 1 : ℕ) : ℝ) * z =
        (1 + 3 / √(Real.log J)) * (j + 1) * lo η l * v489123 η * z := by
      simp only [Sc.v739766, Sc.t, Sc.v066965]; push_cast; ring
    rw [e]
    gcongr
    calc (l : ℝ) ^ c ≤ (Real.log J ^ b) ^ c := pow_le_pow_left₀ w308160 (hΛ l l.2).2 c
      _ = Real.log J ^ (b * c) := (pow_mul _ _ _).symm
      _ ≤ Real.log J ^ _ := pow_le_pow_right₀ (by linarith) (by exact_mod_cast le_max_left _ _)
  · have dep : DependsOn (fun ω => E ω ≠ (L ω : ZMod ((p : ℕ) ^ n))) (I : Set v642603) :=
      fun ω ω' e => by simp only [w736670.2 w653040 e, w736670.2 w251804 e]
    have hat : w648824 ⟨J, l⟩ E L := ⟨hE, by
      simpa [w398963, w432888 dep] using hpr⟩
    rw [w644256 p h h' l j E hE]
    refine (w926297 ⟨p, h, h'⟩ hp E hat).trans ?_
    simp only [Sc.w485201, Sc.t]
    linarith [show (0 : ℝ) ≤ (Real.log J)⁻¹ ^ 5 by positivity]

end w357961.w560388
