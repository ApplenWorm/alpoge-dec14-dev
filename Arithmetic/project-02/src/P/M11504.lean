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
  Λ.Nonempty → (∀ l ∈ Λ, w247121 η l ⊆ v383305 p) → ∀ lam : ℝ≥0, (∀ l ∈ Λ, v579514 η l ≤ lam) → ∃ ζ : w075803.w745122 W n,
    w075803.w216828 ζ (w262536 η Λ) (w207313 η Λ) lam ∧ v307400 ζ (w262536 η Λ) ∧
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
      w369767 (fun ω α => E α ω) →
      dist (ζ E a) (w075803.w158275 𝒥 E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * v489123 η))

set_option linter.unusedSectionVars false in
theorem w303233 [W.IsDense] {D : v873289 W} {l : ℝ} (h : w080701.w478944 p η l) (L : w057328 D η l) (n : ℕ) :
    ∃ T : v501792 D n η l, ∀ j, T.G j = (L.G j).up n :=
  w502244.w180387 h L n

private def w643579 (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, w247121 η l

private theorem w685911 : IsOpen (w643579 η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem w454359 (hI : ∀ l ∈ Λ, w247121 η l ⊆ v383305 p) : w643579 η Λ ⊆ v383305 p := Set.iUnion₂_subset hI

omit [Fact p.Prime] [NeZero p] in
private theorem w429251 (h : w695525.w733118 p η Λ) (w713276 : Λ.Nonempty) : 0 < w262536 η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) w713276
  obtain ⟨-, w512593, w173977, w079641, -⟩ := h.par l hl
  have w970058 : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have w375500 : lo η l < v579514 η l := by rw [lo, v579514]; nlinarith
  nlinarith

omit [NeZero p] in
private theorem w046730 (h : w695525.w733118 p η Λ) (w713276 : Λ.Nonempty) (hI : ∀ l ∈ Λ, w247121 η l ⊆ v383305 p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, v579514 η l ≤ lam) : v364617 p (w868153 (w643579 η Λ)) lam where
  pf := w018765 w685911.measurableSet (w454359 hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, w355081, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l w355081))
  pos := (w311936 h hl).1 ▸ w429251 h w713276

open Classical in
private theorem w558384 [W.IsDense] {D : v873289 W} (S : w911996 D) (h : w695525.w733118 p η Λ)
    (L : ∀ l : Λ, w057328 D η l) (𝒥 : w090445 W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, w369767 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = ((L l).G (j + 1)).up n E) :
    w071719 𝒥 := by
  intro w713276 hI lam hl
  have ok := w046730 h w713276 hI hl
  obtain ⟨w927159, w394330, w305471⟩ := w311936 h hl
  have zeta := S.w870895 (n := n) ok.pf ok.le
  have exact := S.exact w685911 (w454359 hI) ok n
  rw [w643579, w927159] at zeta exact
  rw [w394330] at zeta
  refine ⟨_, zeta, exact, fun E a hE => ?_⟩
  have link : ∀ (l : Λ) (j : Fin n) E, w369767 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (w609296 η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (w551233.w185481 j.2 hE)).symm
  have steps : w727035 p (∑ l ∈ Λ, (lo η l).toNNReal • w609296 η l) := w727035.v078602 fun l hl => (w516697 (hI l hl)).smul _
  rw [S.w280015 hI 𝒥 link hE a]
  exact (S.w343521 ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left w305471 (by positivity))

private theorem w071719.v133105 (c : Core W) {𝒥 : w090445 c.W' n η Λ} (h : w071719 𝒥) {w864376 : w090445 W n η Λ}
    (e : ∀ {σ : Type} [Fintype σ] (E : σ → w131897 → ZMod (p ^ n)) a, w864376.comb E a = c.v133105 (𝒥.comb E a)) :
    w071719 w864376 := by
  intro w713276 hI lam hl
  obtain ⟨ζ, zeta, exact, w305471⟩ := h w713276 hI lam hl
  refine ⟨w843581 c ζ, w097463 c zeta, exact.v133105 c, fun E a hE => ?_⟩
  have w158275 : w075803.w158275 w864376 E a = c.v133105 (w075803.w158275 𝒥 E a) := e _ _
  rw [w158275]
  exact (congrArg (· ^ 2) (c.w188693.dist_eq _ _)).trans_le (w305471 E a hE)

open Classical in
theorem w465671 (W : w630197 p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (h0 : 0 < η) (h4 : η < 1 / 4)
    (hl : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → v579514 η l ≤ lo η l') (hp : 7 ≤ p) :
    ∃ 𝒥 : w090445 W n η Λ, (𝒥.w576916 ∧ w071719 𝒥) ∧ ∀ l : Λ, ∃ S : w379801 W n l η, ∀ (j : Fin n) E, w369767 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.v133105 (S.T.G (j + 1) E) := by
  obtain ⟨c⟩ := w483252 (w682168 p) W
  obtain ⟨D⟩ := w480219 (W := c.W')
  obtain ⟨S⟩ := w187355 D hp
  have h : ∀ l ∈ Λ, w080701.w478944 p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, w057328 D η l := fun l => (w481693 (h l l.2)).some
  choose T hT using fun l : Λ => w303233 (h l l.2) (L l) n
  obtain ⟨𝒥, hK, e⟩ := w362210 h hd T hp ⟨h0, h4⟩
  obtain ⟨w864376, hK', e'⟩ := c.w140537 𝒥 hK
  have ex : w071719 𝒥 := w558384 S ⟨h, hd⟩ L 𝒥 fun l j E hE => by rw [e l j E hE, hT]
  exact ⟨w864376, ⟨hK', ex.v133105 c e'⟩, fun l => ⟨⟨c.W', c.φ, c.w553964 Unit, c.g, c.F, w719260 (T l) (h l l.2)⟩,
    fun j E hE => (e' _ _).trans (congrArg c.v133105 (e l j E hE))⟩⟩
end Prime

theorem w472999 {A : v746865} (d : v622112 A) {C} (h : d.w339979 C) :
    w212418 d fun p _ _ _ 𝒥 => w071719 (p := p) 𝒥 := by
  intro n C₀ C₁ h₀
  obtain ⟨c, hc⟩ := w234926 (n := n) h h₀ C₁
  obtain ⟨b₀, hb⟩ := w138294 (hc.and ((w537993 n (C₀ := C₀) (by omega)).and (w580555.and (w687751 2 1))))
  refine ⟨b₀, fun b hb₀ => ⟨max (b * c) (10 * ((n + 4) * C₀ + 21)), ?_⟩⟩
  filter_upwards [hb b hb₀, eventually_ge_atTop (7 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 3]
    with J H w513829 ht Λ hΛ hd
  have hη : (0 : ℝ) < (Real.log J)⁻¹ ^ 2 := by positivity
  have w018422 : (Real.log J)⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    w465671 (p := p) (A.res p) n _ Λ hη w018422 (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (w513829.trans hJC).trans h₁)
  choose 𝒥 hKN S hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' hL => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.w637976 ⟨J, l⟩ n C₀ ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * C₀ + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ Real.log J by linarith)
    simp only [Sc.t] at hD
    push_cast at h2 ⊢
    linarith
  obtain ⟨y, hy, w757149, w373821, w926297⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) z hz₀ hz' L hL
  refine ⟨y, w757149, hy.fin, hy.mean, hy.range.2 _ (by simp [Sc.t]), ?_, hy.ht.trans ?_, w373821, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [Sc.t]))
  · have h1 : (l : ℝ) ^ c ≤ Real.log J ^ max (b * c) (10 * ((n + 4) * C₀ + 21)) :=
      (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [Sc.v739766, Sc.t, Sc.v066965]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have w578199 : DependsOn (fun ω => E ω ≠ w398963 _ L ω) (I : Set v642603) := fun ω ω' hω => by
      simp only [w398963, w736670.2 hI hω, w736670.2 hI' hω]
    have := w926297 ⟨p, h₁, h₂⟩ hp E ⟨hE, (w432888 w578199).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ (Real.log J)⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Sc.w485201, Sc.t]; linarith)

end w357961.w560388
