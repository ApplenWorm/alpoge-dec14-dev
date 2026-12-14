module

public import P.M68581
public import P.M26407
import P.M31879

namespace w357961.w534253.w357961.w080701.w036615
export _root_.w357961.w080701.w036615 (w626181)
end w357961.w534253.w357961.w080701.w036615
namespace w357961.w534253.w357961.w080701.w368836
export _root_.w357961.w080701.w368836 (w734597)
end w357961.w534253.w357961.w080701.w368836
namespace w357961.w534253.w357961.w080701.Indep
export _root_.w357961.w080701.Indep (w381272)
end w357961.w534253.w357961.w080701.Indep
namespace w357961.w534253.w357961.w080701.w485894
export _root_.w357961.w080701.w485894 (add)
end w357961.w534253.w357961.w080701.w485894
namespace w357961.w534253.w357961.w080701.Le
export _root_.w357961.w080701.Le (trans)
end w357961.w534253.w357961.w080701.Le
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w117804 w025576 w408906 w986775 w145035 w623087)
export _root_.w357961.w080701 (w523772 w628907 w884073 w660867 v387518 w140289)
export _root_.w357961.w080701 (w117678 w935323 w480008 w142077 w197875 w401404)
export _root_.w357961.w080701 (w093033 w467582 w055889 w202074 w632204 w398690)
export _root_.w357961.w080701 (w791363 w385424 w723075 w885876 w922032 w504155)
export _root_.w357961.w080701 (v040221 w315292 w574632 w619936 w517652 w364590)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.w964890
export _root_.w357961.w080701.w964890 (v187697)
end w357961.w534253.w357961.w080701.w964890
namespace w357961.w534253.w357961.w080701.w623087
export _root_.w357961.w080701.w623087 (w252960)
end w357961.w534253.w357961.w080701.w623087
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p}

abbrev w583508 (W : w630197 p) (j : ℕ) : Type := (w131897 → ZMod (p ^ j)) → W.M.F
def w532075 (W : w630197 p) (j : ℕ) : w583508 W j := fun E => w381257 (Finset.range j) fun i => w851296 W (v040221 p i ∘
    E)
def w735784 (W : w630197 p) (j : ℕ) (B : w036615) : w583508 W j := fun E =>
  w381257 (Finset.range j) fun i => w851296 W (fun ω => (E ω).val / p ^ i) ⊞₂ B.v480196 W
def w901719 (D : v873289 W) (j : ℕ) (γ : ℕ → ℝ → ℝ≥0) : w583508 W j := fun E =>
  w381257 (Finset.range j) fun i => D.w173384 (γ i) (w117678 p i ∘ E)
abbrev w583508.up {j : ℕ} (n : ℕ) (x : w583508 W j) : w583508 W n := fun E => x (v040221 p j ∘ E)
def w419586 {j : ℕ} (G : w583508 W j) : w583508 W (j + 1) := fun L => w851296 W (w117678 p 0 ∘ L) ⊞₂ G (w467582 p j ∘ L)
variable (D : v873289 W) (η l : ℝ)
def w744239 (j : ℕ) : w583508 W j := w901719 D j fun _ => w609296 η l
def w688233 (j : ℕ) : w583508 W j := w901719 D j fun _ => 1 - w609296 η l
def w686899 (j : ℕ) : w583508 W (j + 1) := fun L => w688233 D η l j (w467582 p j ∘ L)
def w662315 (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) (i : ℕ) : ℝ → ℝ≥0 :=
  (if i < j then ϱ • w609296 η l else 0) + (if i = 0 then γ * (1 - w609296 η l) else 0) + if i = j then γ
      * w609296 η l else 0
def v201174 (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) : w583508 W (j + 1) := w901719 D (j + 1) (w662315 η l j ϱ γ)

structure w767388 (j : ℕ) (G : w583508 W j) : Prop where
  w228972 : w762319 G
  unit : ∀ (β : (ZMod (p ^ j))ˣ) E, w369767 E → G (fun ω => β * E ω) = G E
  flat : Le G G
  w305471 : ∀ E, w369767 E → w623087 (w532075 W j E) (G E) (w744239 D η l j E)
  mass : ∀ E, w369767 E → w530770 (w851296 W E) (G E) = j * v489123 η
  w246753 : Le (G.up (j + 1)) (w419586 G)

variable {D η l} [W.IsDense]
set_option linter.unusedSectionVars false
open w368836
private theorem w211486 {i j : ℕ} (h : i ∈ Finset.range j) : Finset.range i ⊆ Finset.range j :=
  Finset.range_mono (Finset.mem_range.1 h).le
private theorem w858387 {j i : ℕ} {E : w131897 → ZMod (p ^ j)} (hE : w369767 E) (hi : i < j) {γ : ℝ → ℝ≥0}
    (hγ : w485894 p γ) : v050344 (w117678 p i ∘ E) (D.w173384 γ (w117678 p i ∘ E)) :=
  (D.eqv γ hγ).v062926 (w143573 hE hi)
private theorem w806627 {j : ℕ} {E : w131897 → ZMod (p ^ j)} (hE : w369767 E) : v050344 E (w532075 W j E) :=
  (w140289 E).1.w381257 fun i _ ↦ (w866599 (hE.1.comp _)).mono fun _ _ e ↦ congrArg (v040221 p i) e
theorem w802348 {j : ℕ} {B : w036615} {E : w131897 → ZMod (p ^ j)} (hE : w369767 E) (hB : B.Is E) :
    w560912.w880964 (w532075 W j E) (w735784 W j B E) ∧ (w521195 (w532075 W j E) ∧ v050344 E (w532075 W j E)) ∧
      (w521195 (w735784 W j B E) ∧ B.w662836 (w735784 W j B E)) ∧
      (∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, w485894 p (γ i)) → w560912.w746031 (w532075 W j E) (w735784 W j B E) (w901719 D j
          γ E)) ∧
      ∀ y, B.w932892 W y → w560912.w746031 (w532075 W j E) (w735784 W j B E) y := by
  have w779923 := fun i (hi : i ∈ Finset.range j) ↦ w650511 (W := W) hE hB (w211486 hi)
    (w788366 (Finset.mem_range.1 hi).le) (congrArg (· ⊞₂ B.v480196 W) (w807515 (Finset.mem_range.1
        hi).le))
  have pc := fun i hi ↦ w488738 (w779923 i hi).1
  have pm := fun i hi s (hs : s ⊆ Finset.range j) ↦ w981935 hE (pc i hi)
    (fun k hk ↦ (w779923 i hi).2.2.2.1 k hk _ (w866599 (hE.1.comp (w117678 p k)))) hs
  obtain ⟨o, w974855, w328840, bp⟩ := w666157 (Finset.range j) (fun i hi ↦ (w779923 i hi).1)
    (fun i hi l hl ↦ ⟨by rw [w788366 (Finset.mem_range.1 hl).le]; exact pm i hi _ (w211486 hl),
      (pc i hi).box _
        (by rw [w807515 (Finset.mem_range.1 hl).le]; exact pm i hi _ Finset.sdiff_subset) _
        (w779923 i hi).2.2.2.2.1⟩)
    (fun i hi ↦ (w779923 i hi).2.1) fun i hi ↦ (w779923 i hi).2.2.1
  refine ⟨o, ⟨w974855, w806627 hE⟩, ⟨w328840, (w607628 B).1.w381257 fun i _ ↦ (w607628 B).1.box _
    (((w866599 (hE.1.comp fun x : ZMod (p ^ j) ↦ x.val / p ^ i)).mono fun _ _ e ↦
        by simp [e]).on
      hB.ge) _ B.w208856.2⟩, fun γ hγ ↦ (w560912.w880964.w584887 o _).2 (bp _ fun i hi ↦ (pc i hi).w381257
          fun k hk ↦
    (w779923 i hi).2.2.2.1 k (Finset.mem_range.1 hk) _ (w858387 hE (Finset.mem_range.1 hk) (hγ k))),
    fun y hy ↦ (w560912.w880964.w584887 o _).2 (bp _ fun i hi ↦ (w779923 i hi).2.2.2.2.2 y hy)⟩
theorem w077661 (j : ℕ) : Eqv (w532075 W j) := by
  intro g E hE
  simp only [w532075, w093033]
  exact w660159 fun i _ ↦ w700113 g (hE.1.comp _)
private theorem w246462 {j : ℕ} {L : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 L) :
    w369767 (w117678 p 0 ∘ L) ∧ w369767 (w467582 p j ∘ L) ∧ Indep (w117678 p 0 ∘ L) (w467582 p j ∘ L) :=
  w250976.1 (w879404 hL (w660867 j))
omit [W.IsDense] in
private theorem w369662 {i j : ℕ} (hi : i ≤ j) (L : w131897 → ZMod (p ^ (j + 1))) :
    w851296 W (v040221 p i ∘ w467582 p j ∘ L) = w851296 W (w697364 p (Finset.Ico 1 (i + 1)) L) := by
  refine w715882 (w800284 fun ω ω' h ↦ (w925359 hi).2 fun l hl ↦ by
    simpa [w935323] using h (l + 1) (by simp; omega)) (w143986.2 fun ω ω' h k hk ↦ ?_)
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by simp at hk; omega⟩
  simpa [w935323] using (w925359 hi).1 h l (by simp at hk; omega)
omit [W.IsDense] in
private theorem w101945 {i j : ℕ} (hi : i ≤ j) {L : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 L) :
    w851296 W (v040221 p (i + 1) ∘ L) = w851296 W (w117678 p 0 ∘ L) ⊞₂ w851296 W (v040221 p i ∘ w467582 p j ∘ L) := by
  rw [w369662 hi, w788366 (by omega : i + 1 ≤ j + 1), ← w477284 (s := Finset.Ico
      1 (i + 1)) hL
    (by simp) fun x ↦ by simp; omega, show Finset.range (i + 1) = insert 0 (Finset.Ico 1 (i + 1))
        by ext; simp; omega]
omit [W.IsDense] in
private theorem w632034 {j : ℕ} {L : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 L) :
    w851296 W L = w851296 W (w117678 p 0 ∘ L) ⊞₂ w851296 W (w467582 p j ∘ L) := by
  simpa [w517652, Function.comp_def] using w101945 le_rfl hL
theorem w760382 {j : ℕ} {L : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 L) :
    w532075 W (j + 1) L = (j : ℝ≥0) • w851296 W (w117678 p 0 ∘ L) ⊞₂ w532075 W j (w467582 p j ∘ L) ∧
    w532075 W (j + 1) L = w532075 W j (v040221 p j ∘ L) ⊞₂ w851296 W (v040221 p j ∘ L) := by
  obtain ⟨𝒦, w209780, hd⟩ := w669390 (W := W) hL
  have m := fun s (hs : s ⊆ Finset.range (j + 1)) ↦ w981935 hL (w734597 w209780) hd hs
  have hr : ∀ i ≤ j + 1, w851296 W (v040221 p i ∘ L) ∈ 𝒦 := fun i hi ↦ by
    rw [w788366 hi]; exact m _ fun x ↦ by simp; omega
  unfold w532075
  refine ⟨?_, ?_⟩
  · rw [w179350 w209780 fun i hi ↦ hr i hi.le, w788366 (Nat.zero_le _), Finset.range_zero,
      w703353, w305512, w660159 fun i hi ↦ w101945 (Finset.mem_range.1 hi).le hL,
      w761187 w209780 (fun _ _ ↦ hd 0 (by omega)) fun i hi ↦ by
        rw [w369662 (Finset.mem_range.1 hi).le]; exact m _ fun x ↦ by simp at hi ⊢; omega,
      w975095 w209780 (hd 0 (by omega)), Finset.card_range]
  · rw [w447227 w209780 fun i hi ↦ hr i hi.le]
    exact congrArg (· ⊞₂ _) (w660159 fun i hi ↦ congrArg (w851296 W)
      (funext fun ω ↦ (w619936 (Finset.mem_range.1 hi).le (Nat.le_succ j) (L ω)).symm))
private theorem w376419 (D : v873289 W) {j : ℕ} {E : w131897 → ZMod (p ^ j)} (hE : w369767 E) :
    ∃ 𝒦 : Set W.M.F, w062227 𝒦 ∧ (∀ γ, w485894 p γ → ∀ i < j, D.w173384 γ (w117678 p i ∘ E) ∈ 𝒦) ∧ ∀ x
        ∈ 𝒦, w521195 x := by
  obtain ⟨𝒦, w209780, hb, hN, -⟩ := D.flat (σ := Fin j) (E := fun i ↦ w117678 p i ∘ E) (w775807 hE)
  exact ⟨𝒦, w209780, fun γ hγ i hi ↦ hb γ ⟨i, hi⟩ hγ, fun x hx ↦ (hN x hx).1⟩
theorem w309439 {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, w485894 p (γ i)) : w762319 (w901719 D j γ) := by
  refine ⟨fun g E hE ↦ ?_, fun E hE ↦ ?_⟩
  · simp only [w901719, w093033]
    exact w660159 fun i hi ↦ D.eqv _ (h i) g _ (w143573 hE (Finset.mem_range.1 hi))
  · obtain ⟨𝒦, w209780, hb, hN⟩ := w376419 D hE
    exact hN _ ((w368836.w734597 w209780).w381257 fun i hi ↦ hb _ (h i) i (Finset.mem_range.1 hi))
theorem w625531 {j : ℕ} {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i, w485894 p (γ i)) (h' : ∀ i, w485894 p (γ'
    i)) (c : ℝ≥0)
    {E : w131897 → ZMod (p ^ j)} (hE : w369767 E) : w901719 D j (γ + γ') E = w901719 D j γ E ⊞₂ w901719 D j γ'
        E ∧
      w901719 D j (c • γ) E = c • w901719 D j γ E ∧
      w530770 (w901719 D j γ E) (w901719 D j γ' E) = ∑ i ∈ Finset.range j, ∫ μ, (γ i μ * γ' i μ : ℝ)
               ∂D.m := by
  obtain ⟨𝒦, w209780, hb, -⟩ := w376419 D hE
  have m := fun {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, w485894 p (γ i)) i (hi : i ∈ Finset.range j) ↦
    hb _ (hγ i) i (Finset.mem_range.1 hi)
  have u := fun i (hi : i ∈ Finset.range j) ↦ w143573 hE (Finset.mem_range.1 hi)
  unfold w901719
  refine ⟨(w660159 fun i hi ↦ D.add (h i) (h' i) (u i hi)).trans (w761187 w209780 (m h) (m h')),
    (w660159 fun i hi ↦ D.smul (h i) (u i hi) c).trans (w024786 _ _ _).symm, ?_⟩
  rw [w862793 w209780 ((w734597 w209780).w381257 (m h)) (m h')]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [w044525, w862793 w209780 (m h' k hk) (m h), Finset.sum_eq_single k (fun i hi hik ↦
    w145035 (w417161 hE (Finset.mem_range.1 hk) (Finset.mem_range.1 hi) (Ne.symm hik))
      ((D.w228972 (h' k)).w252960 _ (u k hk)) (w858387 hE (Finset.mem_range.1 hk) (h' k))
      (w858387 hE (Finset.mem_range.1 hi) (h i))) (absurd hk), w044525]
  exact D.w360990 (h k) (h' k) (u k hk)
theorem w918709 {j : ℕ} {E : w131897 → ZMod (p ^ j)} (hE : w369767 E) : w901719 D j (fun _ => 1) E = w851296 W
    E := by
  obtain ⟨𝒦, w209780, hb, -⟩ := w376419 D hE
  have hd : ∀ i < j, w851296 W (w117678 p i ∘ E) ∈ 𝒦 := fun i hi ↦ D.one _ (w143573 hE hi) ▸ hb 1
      (w485894.const 1) i hi
  rw [w982088, w066704 hE w209780 hd subset_rfl]
  exact w660159 fun i hi ↦ D.one _ (w143573 hE (Finset.mem_range.1 hi))
theorem w540388 {j n : ℕ} (h : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, w485894 p (γ i)) {E : w131897 → ZMod
    (p ^ n)}
    (hE : w369767 E) : (w901719 D j γ).up n E = w901719 D n (fun i => if i < j then γ i else 0) E := by
  obtain ⟨𝒦, w209780, hb, -⟩ := w376419 D hE
  unfold w583508.up w901719
  rw [w060105 w209780 h
    (fun i hi ↦ hb _ (by simp [hi, hγ i]) i (hi.trans_le h)) fun i hi w660186 ↦ by
      simp [not_lt.2 hi, D.v665726 (w143573 hE w660186)]]
  exact w660159 fun i hi ↦ by
    simp [Finset.mem_range.1 hi, Function.comp_def, w480008 (Finset.mem_range.1 hi) h]
private theorem w359072 {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, w485894 p (γ i)) {L : w131897 → ZMod (p
    ^ (j + 1))}
    (hL : w369767 L) : w901719 D (j + 1) γ L =
      D.w173384 (γ 0) (w117678 p 0 ∘ L) ⊞₂ w901719 D j (fun i => γ (i + 1)) (w467582 p j ∘ L) := by
  obtain ⟨𝒦, w209780, hb, -⟩ := w376419 D hL
  refine (w179350 w209780 fun i hi ↦ hb _ (hγ i) i hi).trans ?_
  congr 1
  refine w660159 fun i _ ↦ ?_
  congr 1
  exact funext fun ω ↦ (w935323 i j (L ω)).symm
theorem w611913 {j n : ℕ} (h : j ≤ n) {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) {x x' : W.M.F}
    (hx : v050344 (v040221 p j ∘ E) x) (hx' : v050344 (v040221 p j ∘ E) x') (hn : w623087 (w532075 W j (v040221 p j ∘ E)) x x')
        :
    w623087 (w532075 W n E) x x' := by
  have key : ∀ m, j ≤ m → m ≤ n → w623087 (w532075 W m (v040221 p m ∘ E)) x x' := fun m hjm ↦ by
    induction m, hjm using Nat.le_induction with
    | base => exact fun _ => hn
    | succ m hjm ih =>
      intro hmn
      have hm := Nat.le_of_succ_le hmn
      obtain ⟨B', hB'⟩ := w763413 (hE.comp (w884073 hm))
      have w357546 : w704569 (v040221 p j ∘ E) (v040221 p m ∘ E) := fun ω ω' e ↦ by
        simpa [w619936 hjm hm] using congrArg (v040221 p j) e
      have w303567 := w036615.w626181 ((w806627 (W := W) (hE.comp (w884073 hm))).on hB'.ge)
      rw [(w760382 (hE.comp (w884073 hmn))).2, show v040221 p m ∘ v040221 p (m + 1) ∘ E = v040221
          p m ∘ E from
        funext fun ω ↦ w619936 (Nat.le_succ m) hmn (E ω), ← hB'.top]
      exact w723075 (ih hm) B'.w224517 B'.w224517 (w036615.w626181 ((hx.mono w357546).on hB'.ge)) w303567
        (w036615.w626181 ((hx'.mono w357546).on hB'.ge)) w303567
  simpa [Function.comp_def, w517652] using key n h le_rfl
theorem w623087.w117678 {j : ℕ} {E : w131897 → ZMod (p ^ j)} (hE : w369767 E) (hp : 3 ≤ p) {γ : ℕ → ℝ → ℝ≥0}
    (hγ : ∀ i, w485894 p (γ i)) {x : W.M.F} (h : w623087 (w532075 W j E) x (w901719 D j γ E)) :
    (∀ t : ℝ≥0, w521195 (x ⊞₂ t • w532075 W j E)) ∧ w523772 x := by
  obtain ⟨B, hB⟩ := w763413 hE
  obtain ⟨ho, ⟨w974855, w539497⟩, -, hk, hoff⟩ := w802348 (D := D) hE hB
  obtain ⟨𝒦, w209780, hb, -⟩ := w376419 D hE
  refine ⟨w623087.w252960 ho (hk γ hγ) h ((w309439 hγ).w252960 E hE)
    fun q hq ↦ ⟨hoff q ?_, w974855.w520991 (w539497.w590214 hE.1) hq⟩, ?_⟩
  · show w117804 W B.I (B.g⁻¹ • q)
    rw [hq]; exact w964890.v187697 (fun g _ _ _ ↦ hq g) (Finset.disjoint_empty_right _)
  have hy : w523772 (w901719 D j γ E) :=
    (show w901719 D j γ E = _ from w593050 w209780 fun i hi ↦ hb _ (hγ i) i hi) ▸
    D.w997410 hp (w775807 hE) (γ ·) fun i ↦ hγ i
  unfold w523772 at hy ⊢
  rwa [h.v008408.1, h.v008408.2.1]
private theorem w955364 (η l μ : ℝ) : w609296 η l μ = 0 ∨ w609296 η l μ = 1 := by
  unfold w609296
  by_cases h : μ ∈ w247121 η l <;> simp [h]
private theorem w728609 (η l : ℝ) : w485894 p (1 - w609296 η l) :=
  (w485894.const 1).v121055 (w856684 (p := p) η l).1
theorem w935758 {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : w485894 p γ) (i : ℕ) : w485894 p (w662315 η l j ϱ
    γ i) := by
  unfold w662315
  refine w485894.add (w485894.add ?_ ?_) ?_ <;> split_ifs
  exacts [(w856684 η l).smul ϱ, w485894.const 0, hγ.mul (w728609 η l), w485894.const 0,
    hγ.mul (w856684 η l), w485894.const 0]
private theorem w897326 (D : v873289 W) {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) :
    Integrable (fun μ => (γ μ : ℝ)) D.m := by
  obtain ⟨hfin, hsupp, -⟩ := D.w550038
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  have hae : ∀ᵐ μ ∂D.m, μ ∈ Set.Ico (1 : ℝ) p := by rw [ae_iff]; exact hsupp
  filter_upwards [hae] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
private theorem v154376 (D : v873289 W) {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ) (hγ' : w485894 p
    γ') :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) D.m := by
  simpa [Pi.mul_apply, NNReal.coe_mul] using w897326 D (hγ.mul hγ')
private theorem w926350 (j : ℕ) (ϱ w457498 : ℝ≥0) (γ γ' : ℝ → ℝ≥0) (μ : ℝ) :
    ∑ i ∈ Finset.range (j + 1), (w662315 η l j ϱ γ i μ * w662315 η l j w457498 γ' i μ : ℝ) =
      ϱ * w457498 * (j * w609296 η l μ) + γ μ * γ' μ := by
  have key : ∀ i ∈ Finset.range (j + 1), (w662315 η l j ϱ γ i μ * w662315 η l j w457498 γ' i μ : ℝ) =
      (if i < j then (ϱ : ℝ) * w457498 * w609296 η l μ else 0) +
        ((if i = 0 then (γ μ : ℝ) * γ' μ * (1 - w609296 η l μ) else 0) +
          if i = j then (γ μ : ℝ) * γ' μ * w609296 η l μ else 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [w662315, Pi.add_apply]
    rcases w955364 η l μ with h | h <;> split_ifs <;> simp_all <;> omega
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq', Finset.sum_range_succ, if_neg (lt_irrefl j), add_zero,
    Finset.sum_congr rfl fun i hi ↦ if_pos (Finset.mem_range.1 hi)]
  simp
  ring
private theorem w478944.v395425 (h : w478944 p η l) : 3 ≤ p := by
  have := h.w868376
  omega
theorem w797418 (h : w478944 p η l) {j : ℕ} {ϱ w457498 : ℝ≥0} {γ γ'} (hγ : w485894 p γ) (hγ' : w485894 p γ')
    {L : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 L) : w530770 (v201174 D η l j ϱ γ L) (v201174 D η l j w457498 γ' L) =
      ϱ * w457498 * (j * v489123 η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂w099946 p := by
  have hA := w897326 D (w856684 η l)
  unfold v201174
  rw [(w625531 (w935758 hγ) (w935758 (j := j) hγ') 0
      hL).2.2,
    ← integral_finset_sum _ fun i _ ↦ v154376 D (w935758 hγ i) (w935758 hγ' i)]
  simp_rw [w926350]
  rw [integral_add ((hA.const_mul (j : ℝ)).const_mul ((ϱ : ℝ) * w457498)) (v154376 D hγ hγ'),
    integral_const_mul, integral_const_mul, D.w288990 (w478944.v395425 h), (w478944.w172837 h).1]
section w180501
variable {j : ℕ} {E : w131897 → ZMod (p ^ j)}
private theorem w124694 (D : v873289 W) (η l : ℝ) : w762319 (w744239 D η l j) :=
  w309439 fun _ ↦ w856684 η l
private theorem w826317 (D : v873289 W) (η l : ℝ) : w762319 (w688233 D η l j) :=
  w309439 fun _ ↦ w728609 η l
private theorem w745563 (hE : w369767 E) : w744239 D η l j E ⊞₂ w688233 D η l j E = w851296 W E := by
  unfold w744239 w688233
  rw [← (w625531 (fun _ ↦ w856684 η l) (fun _ ↦ w728609 η l) 0 hE).1,
    show ((fun _ : ℕ ↦ w609296 η l) + fun _ ↦ 1 - w609296 η l) = fun _ ↦ 1 from funext fun _ ↦ funext
        fun μ ↦ by
      rcases w955364 η l μ with h | h <;> simp [h], w918709 hE]
private theorem w674919 (hE : w369767 E) : w530770 (w744239 D η l j E) (w688233 D η l j E) = 0 := by
  unfold w744239 w688233
  rw [(w625531 (fun _ ↦ w856684 η l) (fun _ ↦ w728609 η l) 0 hE).2.2]
  refine Finset.sum_eq_zero fun i _ ↦ integral_eq_zero_of_ae (Filter.Eventually.of_forall fun μ ↦
      ?_)
  rcases w955364 η l μ with h | h <;> simp [h]
private theorem w427984 (h : w478944 p η l) (hE : w369767 E) : w225675 (w744239 D η l j E) ^ 2 = j * v489123 η := by
  rw [← w206583]
  unfold w744239
  rw [(w625531 (fun _ ↦ w856684 η l) (fun _ ↦ w856684 η l) 0 hE).2.2, D.w288990 (w478944.v395425
      h)]
  have e : ∀ μ, (w609296 η l μ : ℝ) * w609296 η l μ = w609296 η l μ := fun μ ↦ by
    rcases w955364 η l μ with h | h <;> simp [h]
  simp only [e, (w478944.w172837 h).1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
private theorem w012943 (D : v873289 W) (η l : ℝ) (hE : w369767 E) : w530770 (w851296 W E) (w688233 D η l j E) = w225675
    (w688233 D η l j E) ^ 2 := by
  rw [← w206583, ← w918709 (D := D) hE]
  unfold w688233
  rw [(w625531 (γ := fun _ ↦ 1) (fun _ ↦ w485894.const 1) (fun _ ↦ w728609 η l) 0 hE).2.2,
    (w625531 (fun _ ↦ w728609 η l) (fun _ ↦ w728609 η l) 0 hE).2.2]
  refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun μ ↦ ?_)
  rcases w955364 η l μ with h | h <;> simp [h]
end w180501

section F
variable {j : ℕ} {A A' : w583508 W j}
private theorem w422537 (hA : w762319 A) : w762319 (w419586 A) := by
  refine ⟨fun g L hL ↦ ?_, fun L hL ↦ ?_⟩ <;> obtain ⟨h0, h1, hi⟩ := w246462 hL
  · simp only [w419586, w497732, w700113 g h0.1, hA.eqv g _ h1] <;> rfl
  · exact (w025576 hi (w386961 h0.1) (w866599 h0.1) (hA.eqv.v062926 h1)).2 (hA.w252960 _ h1)
private theorem w064650 {n : ℕ} (h : j ≤ n) (A : w583508 W j) : (w419586 A).up (n + 1) = w419586 (A.up n) := by
  funext L
  show w851296 W (w117678 p 0 ∘ v040221 p (j + 1) ∘ L) ⊞₂ A (w467582 p j ∘ v040221 p (j + 1) ∘ L) =
    w851296 W (w117678 p 0 ∘ L) ⊞₂ A (v040221 p j ∘ w467582 p n ∘ L)
  simp only [Function.comp_def, w480008 (Nat.succ_pos j) (by omega : j + 1 ≤ n + 1), w612643 h]
private theorem w933912 {L L' : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 (v908891 L L')) {x y : W.M.F}
    (hx : v050344 (w467582 p j ∘ L) x) (hy : v050344 (w467582 p j ∘ L') y) :
    (w851296 W (w117678 p 0 ∘ L) ⊞₂ x) ⊞₂ (w851296 W (w117678 p 0 ∘ L') ⊞₂ y) =
      w851296 W (v908891 (w117678 p 0 ∘ L) (w117678 p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    w369767 (v908891 (w467582 p j ∘ L) (w467582 p j ∘ L')) ∧
    Indep (v908891 (w117678 p 0 ∘ L) (w117678 p 0 ∘ L')) (v908891 (w467582 p j ∘ L) (w467582 p j ∘ L')) := by
  let e := Equiv.ofBijective _ (w660867 (p := p) j)
  obtain ⟨hd, hh, hi⟩ := (w250976 (E := v908891 (w117678 p 0 ∘ L) (w117678 p 0 ∘ L'))
    (E' := v908891 (w467582 p j ∘ L) (w467582 p j ∘ L'))).1
    (w879404 hL ((e.prodCongr e).trans (Equiv.prodProdProdComm _ _ _ _)).bijective)
  have w223204 := (w250976.1 hd).2.2
  have fx := hx.mono (w918754 _ (w467582 p j ∘ L'))
  have w971534 := hy.mono (w240671 (w467582 p j ∘ L) _)
  refine ⟨?_, hh, hi⟩
  rw [(w878789 w223204).1]
  exact (w986775 hi (w386961 w223204.1) (w386961 w223204.2.1) ((w878789 (W := W) w223204).1 ▸ w386961 hd.1)
    ((w866599 w223204.1).mono (w918754 _ _)) ((w866599 w223204.2.1).mono (w240671 _ _)) fx w971534).2.2
private theorem w958317 (hA : Eqv A) (hF : Le A (w851296 W)) (hA' : Eqv A') (h : Le A A') : Le (w419586 A)
    (w419586 A') := by
  intro L L' w257914
  obtain ⟨κ, hκ⟩ := w055889 (p := p) j
  have u := w246462 (w250976.1 w257914).1
  have w971534 := hA'.v062926 (w246462 (w250976.1 w257914).2.1).2.1
  have w041028 := w933912 w257914 (hA.v062926 u.2.1) w971534
  have hUV := w250976.1 w041028.2.1
  have hU := (w041028.2.2.v084743 hUV.2.2).2
  obtain ⟨h1, h2⟩ := Indep.w381272 hUV.1 hU fun w ↦ Equiv.addRight (κ w.1.1 w.1.2)
  replace h1 : w369767 fun ω ↦ w467582 p j (L ω) + κ (w117678 p 0 (L ω)) (w117678 p 0 (L' ω)) := h1
  have w512847 := w041028.2.2.mono (fun _ _ ↦ id) (w240671 _ (w467582 p j ∘ L'))
  unfold w419586
  rw [(w933912 (w082672 w257914) (hA.v062926 (w246462 (w250976.1 (w082672 w257914)).1).2.1)
      w971534).1, w041028.1,
    w715882 (Z := v908891 (w117678 p 0 ∘ fun ω ↦ L ω + L' ω) (w117678 p 0 ∘ L')) (Z' := v908891 (w117678 p 0 ∘ L)
        (w117678 p 0 ∘ L'))
      (fun _ _ e ↦ by simp_all [v908891, w142077]) fun _ _ e ↦ by
        simp only [v908891, Prod.mk.injEq, Function.comp_apply, w142077] at e ⊢
        exact ⟨by simpa [e.2] using e.1, e.2⟩,
    show w467582 p j ∘ (fun ω ↦ L ω + L' ω) = fun ω ↦ (w467582 p j (L ω) + κ (w117678 p 0 (L ω)) (w117678 p 0 (L'
        ω))) +
      (w467582 p j ∘ L') ω from funext fun ω ↦ (hκ _ _).trans (add_right_comm _ _ _),
    h _ _ (w250976.2 ⟨h1, hUV.2.1, h2.mono (fun _ _ ↦ id) (w240671 _ _)⟩),
    (w408906 (h2.v084743 w512847).2 (w386961 w512847.1) (w866599 w512847.1) ((hA.v062926 h1).mono (w918754 _ _))
      (w971534.mono (w240671 _ _))).2,
    (w408906 w041028.2.2 (w386961 w512847.1) (w866599 w512847.1) ((hA.v062926 u.2.1).mono (w918754 _ _)) (w971534.mono
        (w240671 _ _))).2]
  exact congrArg (· ⊞₂ _) (w411522 hA hF u.2.1 (hU.mono (fun _ _ ↦ id) (w918754 _ _)) fun z ↦ κ
      z.1 z.2)
end F

set_option linter.unusedVariables false in
theorem w081718 (h : w478944 p η l) : w767388 D η l 0 fun _ => 0 := by
  refine ⟨⟨fun g E _ ↦ w834850 g, fun _ _ ↦ w019281⟩, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun E _ ↦ ?_, fun E _ ↦ ?_, fun _ _ _ ↦ rfl⟩
  · have e : w744239 D η l 0 E = 0 := by unfold w744239 w901719; rw [Finset.range_zero, w715694]
    rw [e]; exact w922032 (t := 0)        rfl
  · simp
namespace w767388
variable (h : w478944 p η l) {j : ℕ} {G : w583508 W j} (hG : w767388 D η l j G)
include h hG
theorem w803044 {E} (hE : w369767 E) : w225675 (G E) ^ 2 = j * v489123 η := by
  rw [(hG.w305471 E hE).v008408.2.1]; exact w427984 h hE
theorem v774571 {E} (hE : w369767 E) : G E ⊞₂ w688233 D η l j E = w851296 W E ∧ w530770 (G E) (w688233 D η l j E) = 0 := by
  obtain ⟨B, hB⟩ := w763413 hE
  have X := w802348 (D := D) hE hB
  have h0 : w530770 (G E) (w688233 D η l j E) = 0 := le_antisymm ((w885876 X.1 (X.2.2.2.1 _ fun _ ↦
      w856684 η l)
    (X.2.2.2.1 _ fun _ ↦ w728609 η l) (hG.w305471 E hE) (w922032 (t := 0) rfl)).1.trans_eq
        (w674919 hE))
    (w398690 hG.w228972 hG.flat hE (((w826317 D η l).eqv.v062926 hE).w982659 hE.1))
  have e1 := w909958 (G E) (w688233 D η l j E)
  have e2 := w909958 (w744239 D η l j E) (w688233 D η l j E)
  rw [w745563 hE, w674919 hE, w427984 h hE] at e2
  rw [hG.w803044 h hE, h0] at e1
  refine ⟨(w966426 ?_ ?_).symm, h0⟩
  · nlinarith [w603083 (w851296 W E), w603083 (G E ⊞₂ w688233 D η l j E)]
  · linarith [hG.mass E hE, w012943 D η l hE]
theorem w963061 : Le G (w851296 W) :=
  w995287 (w503721 hG.w228972 hG.w228972.eqv (w826317 D η l).eqv hG.flat)
    (fun _ _ ↦ rfl) fun E hE ↦ (hG.v774571 h hE).1
omit h hG in
private theorem w464244 {n : ℕ} (hn : j ≤ n) :
    Le (fun E : w131897 → ZMod (p ^ n) => w851296 W (v040221 p j ∘ E)) (w851296 W) := by
  intro E E' h
  show w851296 W (v040221 p j ∘ fun ω ↦ E ω + E' ω) ⊞₂ w851296 W E' = w851296 W (v040221 p j ∘ E) ⊞₂ w851296 W E'
  rw [← (w878789 ((w250976.1 (w082672 h)).2.2.mono (Y := v040221 p j ∘ fun ω ↦ E ω + E' ω)
      (fun _ _ e ↦ congrArg (v040221 p j) e) fun _ _ e ↦ e)).1, ← (w878789 ((w250976.1 h).2.2.mono
      (Y := v040221 p j ∘ E) (fun _ _ e ↦ congrArg (v040221 p j) e) fun _ _ e ↦ e)).1]
  exact w715882 (fun _ _ e ↦ by simp_all [v908891, w315292 hn]) fun _ _ e ↦ by
    simp only [v908891, Prod.mk.injEq, Function.comp_apply, w315292 hn] at e ⊢
    exact ⟨by simpa [e.2] using e.1, e.2⟩
omit h hG in
private theorem w872190 {n : ℕ} (hn : j ≤ n) {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) :
    w851296 W E = w851296 W (w697364 p (Finset.range n \ Finset.range j) E) ⊞₂ w851296 W (v040221 p j ∘ E) ∧
      Indep (w697364 p (Finset.range n \ Finset.range j) E) (v040221 p j ∘ E) := by
  have hi := (w099685 (t := Finset.range j) hE Finset.sdiff_subset
    (fun x hx ↦ by simp at hx ⊢; omega) Finset.sdiff_disjoint).mono (fun _ _ e ↦ e)
    (w800284 fun ω ω' h ↦ (w925359 hn).2 fun l hl ↦ h l (by simpa using hl))
  refine ⟨(w715882 (Z' := v908891 (w697364 p (Finset.range n \ Finset.range j) E) (v040221 p j ∘ E))
    (fun ω ω' e ↦ w770522 fun i hi' ↦ ?_) fun _ _ e ↦ by unfold w697364; simp [e]).trans (w878789
        hi).1, hi⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 e
  by_cases hij : i < j
  · exact (w925359 hn).1 h2 i hij
  · exact congrFun h1 ⟨i, by simp; omega⟩
theorem w649889 {n : ℕ} (hn : j ≤ n) : w762319 (G.up n) ∧ Le (G.up n) (G.up n) ∧ Le (G.up n) (w851296 W) ∧
    (∀ (β : (ZMod (p ^ n))ˣ) E, w369767 E → G.up n (fun ω => β * E ω) = G.up n E) ∧
    (∀ E, w369767 E → w530770 (w851296 W E) (G.up n E) = j * v489123 η) ∧
    ∀ E, w369767 E → w623087 (w532075 W n E) (G.up n E) (w901719 D n (fun i => if i < j then w609296 η l else 0)
        E) := by
  have b := w884073 (p := p) hn
  have hr : ∀ {E : w131897 → ZMod (p ^ n)}, w369767 E → w369767 (v040221 p j ∘ E) := (·.comp b)
  refine ⟨w598051 hG.w228972 b, w172352 hG.flat b (w315292 hn), (w172352 (hG.w963061 h) b (w315292
      hn)).trans
    (hG.w228972.eqv.comp b) (w598051 w236607 b) w401404 (w464244 hn), fun β E hE ↦ ?_, fun E hE ↦ ?_,
    fun E hE ↦ ?_⟩
  · unfold w583508.up
    rw [← hG.unit (w385424 hn β.isUnit).unit _ (hr hE)]
    congr 1; funext ω; simp [w574632 hn]
  · obtain ⟨e, hi⟩ := w872190 (W := W) hn hE
    rw [e, w627729 hi (w386961 hi.1) (w866599 hi.1) (w866599 hi.2.1) (hG.w228972.eqv.v062926 (hr hE))]
    exact hG.mass _ (hr hE)
  · have := w611913 hn hE (hG.w228972.eqv.v062926 (hr hE)) ((w124694 D η l).eqv.v062926 (hr hE)) (hG.w305471 _ (hr
      hE))
    rwa [show w744239 D η l j (v040221 p j ∘ E) = _ from w540388 hn (fun _ ↦ w856684 η l) hE] at this
theorem w628497 : w762319 (w419586 G) :=
  w422537 hG.w228972
theorem w427619 {L} (hL : w369767 L) : w419586 G L ⊞₂ w686899 D η l j L = w851296 W L := by
  obtain ⟨h0, h1, hi⟩ := w246462 hL
  unfold w419586 w686899
  rw [← (w408906 hi (w386961 h0.1) (w866599 h0.1) (hG.w228972.eqv.v062926 h1)
      ((w826317 D η l).eqv.v062926 h1)).2, (hG.v774571 h h1).1, w632034 hL]
theorem w990956 {L} (hL : w369767 L) : w530770 (w851296 W L) (w419586 G L) = Real.log p + j * v489123 η ∧
    w225675 (w419586 G L) ^ 2 = Real.log p + j * v489123 η := by
  obtain ⟨h0, h1, hi⟩ := w246462 hL
  have hH : w225675 (w851296 W (w117678 p 0 ∘ L)) ^ 2 = Real.log p := by rw [w761826 h0.1, h0.H, ZMod.card]
  have hN := w145035 hi (w386961 h0.1) (w866599 h0.1) (hG.w228972.eqv.v062926 h1)
  have h2 : w521195 (w851296 W (w117678 p 0 ∘ L) ⊞₂ w851296 W (w117678 p 0 ∘ L)) := by
    rw [← one_smul ℝ≥0 (w851296 W (w117678 p 0 ∘ L)), w224828]; exact (w386961 h0.1).smul _
  unfold w419586
  constructor
  · rw [w632034 hL, (w986775 hi (w386961 h0.1) (w386961 h0.1) h2 (w866599 h0.1) (w866599 h0.1)
      (w866599 h1.1) (hG.w228972.eqv.v062926 h1)).2.1, w206583, hH, hG.mass _ h1]
  · rw [w909958, hH, hG.w803044 h h1, hN]; ring
theorem w665601 (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : w369767 L) : w419586 G (fun ω => β * L ω) = w419586 G
    L := by
  obtain ⟨h0, h1, hi⟩ := w246462 hL
  obtain ⟨κ, hκ⟩ := w632204 j β.1
  let u := (w385424 (Nat.le_succ j) β.isUnit).unit
  unfold w419586
  rw [show w117678 p 0 ∘ (fun ω ↦ β.1 * L ω) = fun ω ↦ w117678 p 0 (β : ZMod (p ^ (j +
      1))) * (w117678 p 0 ∘ L) ω from
      funext fun _ ↦ w197875 _ _, w191077.w082407 ((w791363 _).1 β.isUnit),
    show w467582 p j ∘ (fun ω ↦ β.1 * L ω) = fun ω ↦ u.1 * w467582 p j (L ω) + κ ((w117678
        p 0 ∘ L) ω) from
      funext fun ω ↦ hκ (L ω), w411522 hG.w228972.eqv (hG.w963061 h) (E := fun ω ↦ u.1 * w467582 p j (L ω))
          (w879404 h1 (Units.mulLeft u).bijective)
      (hi.symm.mono (fun _ _ e ↦ congrArg (u.1 * ·) e) fun _ _ e ↦ e) κ]
  exact congrArg (_ ⊞₂ ·) (hG.unit u _ h1)
theorem w792557 : Le (w419586 G) (w419586 G) :=
  w958317 hG.w228972.eqv (hG.w963061 h) hG.w228972.eqv hG.flat
omit h hG in
private theorem w755476 (D : v873289 W) (η l : ℝ) (j : ℕ) : w762319 (w686899 D η l j) :=
  w598051 (w826317 D η l) (w628907 j)
theorem w310133 : Le (w419586 G) (w851296 W) :=
  w995287 (w503721 (hG.w628497 h) (hG.w628497 h).eqv
    (w755476 D η l j).eqv
    (hG.w792557 h)) (fun _ _ ↦ rfl) fun L hL ↦ hG.w427619 h hL
theorem w167717 {L L' : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 (v908891 L L')) :
    w419586 G (fun ω => L ω + p * L' ω) ⊞₂ G.up (j + 1) L' =
      w419586 G L ⊞₂ G.up (j + 1) L' := by
  obtain ⟨-, w228491, w951392⟩ := (w250976 (E := w117678 p 0 ∘ L) (E' := v908891 (w467582 p j ∘ L) (v040221 p j ∘
      L'))).1
    (w879404 (w536229 hL (w546029 (.ofBijective _ (w660867 j)))
      (w884073 (Nat.le_succ j))) (Equiv.prodAssoc _ _ _).bijective)
  have u := w250976.1 w228491
  have w971688 := (hG.w228972.eqv.v062926 u.2.1).mono (w240671 (w467582 p j ∘ L) _)
  unfold w419586 w583508.up
  rw [show w117678 p 0 ∘ (fun ω ↦ L ω + (p : ZMod _) * L' ω) = w117678 p 0 ∘ L from
      funext fun ω ↦ by rw [Function.comp_apply, ← w364590, (w202074 j _ _).2]; rfl,
    show w467582 p j ∘ (fun ω ↦ L ω + (p : ZMod _) * L' ω) =
      fun ω ↦ (w467582 p j ∘ L) ω + (v040221 p j ∘ L') ω from
      funext fun ω ↦ by rw [Function.comp_apply, ← w364590, (w202074 j _ _).1]; rfl,
    ← (w408906 w951392 (w386961 w951392.1) (w866599 w951392.1) ((hG.w228972.eqv.v062926 (w250976.1 (w082672
        w228491)).1).mono
      fun _ _ e ↦ congrArg (fun q ↦ q.1 + q.2) e) w971688).2, hG.flat _ _ w228491,
    (w408906 w951392 (w386961 w951392.1) (w866599 w951392.1) ((hG.w228972.eqv.v062926 u.1).mono (w918754 _ _)) w971688).2]
theorem w351929 {L} (hL : w369767 L) : w530770 (w419586 G L) (G.up (j + 1) L) = j * v489123 η ∧
    w530770 (w686899 D η l j L) (G.up (j + 1) L) = 0 ∧
    ∀ a b : ℝ≥0, w521195 (a • w419586 G L ⊞₂ b • G.up (j + 1) L) := by
  obtain ⟨w057762, w785338, w371417, -, w517237, -⟩ := hG.w649889 h (Nat.le_succ j)
  have fN := hG.w628497 h
  have cN := w755476 D η l j
  have h1 := w504155 (δ := 0) (f := id) w057762
    (w995287 w371417 (fun _ _ ↦ rfl) fun E _ ↦ (one_smul ℝ≥0 (w851296 W E)).symm)
    hL.1 hL (fN.eqv.v062926 hL) (w926649 hG.w246753 hL)
  have h2 := w398690 w057762 w785338 hL ((cN.eqv.v062926 hL).w982659 hL.1)
  have h3 := w828581 (G.up (j + 1) L) (w419586 G L) (w686899 D η l j L)
  rw [hG.w427619 h hL, w044525 _ (w851296 W L), w517237 L hL] at h3
  rw [zero_mul, sub_zero, Function.id_comp, show w225675 (G.up (j + 1) L) ^ 2 = j * v489123 η from
    hG.w803044 h (hL.comp (w884073 (Nat.le_succ j)))] at h1
  obtain ⟨B, hB⟩ := w763413 hL
  have w196036 := (fN.eqv.v062926 hL).on hB.ge
  obtain ⟨ho, w133564, w515693, hk⟩ := v387518 ⟨fN.w252960 L hL, w196036⟩ ⟨cN.w252960 L hL, (cN.eqv.v062926 hL).on hB.ge⟩
    ((hG.w427619 h hL).trans hB.top.symm)
  refine ⟨by rw [w044525]; linarith, by rw [w044525]; linarith, fun a b ↦ ?_⟩
  rw [w661912]
  refine (w524001 ho ⟨fN.w252960 L hL, w196036.w590214⟩ ⟨w133564, w515693.w590214⟩ ((w057762.w252960 L hL).smul b)
    ((hk _ ((w607628 B).1.smul b _ ((w057762.eqv.v062926 hL).on hB.ge))).2 ?_) a).1
  rw [hB.top, w126598, w126598, w126598, w044525 _ (w851296 W L), w517237 L hL]
  nlinarith [mul_nonneg b.2 (sub_nonneg.2 h1), mul_nonneg b.2 h2]
theorem w955512 : w762319 (w686899 D η l j) :=
  w755476 D η l j
theorem w368337 {L} (hL : w369767 L) : w623087 (w532075 W (j + 1) L) (w419586 G L) (v201174 D η l j 1 1 L) ∧
    w623087 (w532075 W (j + 1) L) (G.up (j + 1) L) (v201174 D η l j 1 0 L) := by
  obtain ⟨h0, h1, hi⟩ := w246462 hL
  refine ⟨?_, ?_⟩
  · rw [(w760382 hL).1, show v201174 D η l j 1 1 L = w851296 W (w117678 p 0 ∘ L) ⊞₂ w744239 D η l j (w467582 p j ∘ L) by
      rw [v201174, w359072 (w935758 (γ := 1) (.const 1)) hL, show w662315 η l j 1 1
          0 = 1 by
        funext μ; simp only [w662315, Pi.add_apply]; rcases w955364 η l μ with h | h <;>
            split_ifs <;> simp_all,
        D.one _ h0]
      congr 1
      exact w660159 fun i hi ↦ congrArg (D.w173384 · _) (funext fun μ ↦ by
        simp only [w662315, Pi.add_apply]; split_ifs <;> simp_all <;> omega)]
    exact w433596 hi (w386961 h0.1) (w866599 h0.1) (w806627 h1) (hG.w228972.eqv.v062926 h1) ((w124694 D η
        l).eqv.v062926 h1) _
      (hG.w305471 _ h1)
  · convert (hG.w649889 h (Nat.le_add_right j 1)).2.2.2.2.2 L hL using 2
    unfold v201174; congr 1; funext i μ; simp only [w662315, Pi.add_apply]; split_ifs <;> simp_all <;>
        omega
set_option linter.unusedVariables false in
theorem w497475 {G' : w583508 W (j + 1)} (hG' : w762319 G') (hF : Le G' (w851296 W)) (h₁ : Le (G.up (j + 1)) G')
    (h₂ : Le G' (w419586 G)) : Le (G'.up (j + 2)) (w419586 G') := by
  obtain ⟨w057762, -, w371417, -⟩ := hG.w649889 h (Nat.le_succ j)
  have h' : Le ((w419586 G).up (j + 1 + 1)) (w419586 G') := by
    rw [w064650 (Nat.le_succ j) G]; exact w958317 w057762.eqv w371417 hG'.eqv h₁
  exact Le.trans (hG'.eqv.comp (w884073 (Nat.le_succ (j + 1))))
    (w598051 (hG.w628497 h) (w884073 (Nat.le_succ (j + 1)))) (w422537 hG').eqv
    (w172352 h₂ (w884073 (Nat.le_succ (j + 1))) (w315292 (Nat.le_succ (j + 1)))) h'
end w767388

end w357961.w534253.w357961.w080701
