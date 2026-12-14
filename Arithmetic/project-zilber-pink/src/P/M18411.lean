module
public import P.M79261
import P.M08120

namespace w357961.w534253
end w357961.w534253
open w357961.w534253
@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w560388.w558297
open _root_.w357961
open w903466 w080701
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {n j j' : ℕ}
inductive v893965 (D : v873289 W) (E : w131897 → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | w324956 {η l : ℝ} (h : w080701.w478944 p η l) (hI : w247121 η l ⊆ v383305 p) (L : w057328 D η l) {j : ℕ}
      (hj : j ≤ n) : v893965 D E ((L.G j).up n E) (low D n (w609296 η l) j E)
  | top : v893965 D E (w851296 W E) (w851296 W E)
structure w889322 (D : v873289 W) (γ : ℝ → ℝ≥0) (X : ∀ j, w583508 W j) : Prop where
  w740982 : w485894 p γ
  span : ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : w131897 → ZMod (p ^ n)⦄, w369767 E →
    Span (v893965 D E) ((X j).up n E) (low D n γ j E)
  eqv : ∀ j, Eqv (X j)
  unit : ∀ j (β : (ZMod (p ^ j))ˣ) E, w369767 E → X j (fun ω => β * E ω) = X j E
  sh : ∀ (n j j' : ℕ) (i : Fin 2), j ≤ n → j' ≤ n → j ≤ j' + i →
    w695525.w681938 ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((X j).up n) ((X j').up n)
variable {D : v873289 W} [W.IsDense] {E : w131897 → ZMod (p ^ n)} {γ γ' : ℝ → ℝ≥0}
  {X X' : ∀ j, w583508 W j}
omit [W.IsDense] in
theorem w916114 (x : w583508 W j) : x.up j = x :=
  funext fun E => congrArg x (funext fun ω => w517652 (E ω))
theorem w750204 (hp : 7 ≤ p) (hE : w369767 E) (h : w485894 p γ) (hj : j ≤ n) :
    w530770 (w851296 W E) (low D n γ j E) = j * w254600 p γ := by
  have top : w851296 W E = low D n (fun _ => 1) n E := by
    rw [← w918709 (D := D) hE, low]
    exact w695525.w057658 (fun i hi => by unfold w043184; split_ifs; rfl) E
  rw [top, w335412 hp hE (w485894.const 1) h le_rfl, min_eq_right hj]
  simp [w025060, w254600]
private theorem w715502 (hE : w369767 E) : low D n 0 j E = 0 := by
  rw [low, show w043184 (0 : ℝ → ℝ≥0) j = 0 from funext fun i => by simp [w043184]]
  exact w695525.w217297 hE
private theorem w592035 (hE : w369767 E) (h : w485894 p γ) (c : ℝ≥0) :
    low D n (c • γ) j E = c • low D n γ j E := by
  unfold low
  rw [← w695525.w158565 hE (w228020 h j)]
  exact congrArg (w901719 D n · E) (funext fun i => by by_cases hi : i < j <;> simp [w043184, hi])
private theorem w782709 (hE : w369767 E) (h : w485894 p γ) (h' : w485894 p γ') :
    low D n (γ + γ') j E = low D n γ j E ⊞₂ low D n γ' j E := by
  unfold low
  rw [← (w625531 (w228020 h j) (w228020 h' j) 1 hE).1]
  exact congrArg (w901719 D n · E) (funext fun i => by by_cases hi : i < j <;> simp [w043184, hi])
variable (D) in
theorem w164239 (hp : 7 ≤ p) (hE : w369767 E) :
    ∃ w264715, w941028 (w532075 W n E) w264715 (w695525.w604208 D E) (v893965 D E) := by
  obtain ⟨w264715, w224517, w990904⟩ := w535709 D hE
  have mass : ∀ {η l : ℝ} (h : w080701.w478944 p η l) (L : w057328 D η l) {j : ℕ}, j ≤ n →
      w530770 (low D n (w609296 η l) j E) (w851296 W E) ≤ w530770 ((L.G j).up n E) (w851296 W E) := by
    intro η l h L j hj
    rw [w044525, w044525 _ (w851296 W E), w750204 hp hE (w856684 _ _) hj, w254600, h.w172837.1,
      ((L.good _).w649889 h hj).2.2.2.2.1 E hE]
  refine ⟨w264715, w224517, w695525.w770315 hE, w990904, fun x y hxy => ?_, fun x y hxy => ?_,
    fun x y x' y' hxy hxy' => ?_⟩
  · cases hxy
    exacts [w619282 (w856684 _ _) _, ⟨_, fun _ => w485894.const 1, (w918709 hE).symm⟩]
  · cases hxy with | w324956 h _ L hj => exact w601602 h L hj hE | top => exact w623087.v419109 _ _
  · cases hxy with
    | w324956 h hI L hj =>
      cases hxy' with
      | w324956 h' hI' L' hj' => rw [w335412 hp hE (w856684 _ _) (w856684 _ _) hj,
          w843773 h h' hI hI' L L' hj hj' hE]
      | top => exact mass h L hj
    | top =>
      cases hxy' with
      | w324956 h' hI' L' hj' => rw [w044525, w044525 (w851296 W E)]; exact mass h' L' hj'
      | top => exact le_rfl

namespace w889322
variable (hp : 7 ≤ p) (F : w889322 D γ X)
include hp F
theorem w305471 (hj : j ≤ n) (hE : w369767 E) : w623087 (w532075 W n E) ((X j).up n E) (low D n γ j E) :=
  (w164239 D hp hE).choose_spec.w882150 (F.span hj hE)
theorem w360990 (F' : w889322 D γ' X') (hj : j ≤ n) (hj' : j' ≤ n) (hE : w369767 E) :
    w530770 ((X j).up n E) ((X' j').up n E) = w530770 (low D n γ j E) (low D n γ' j' E) :=
  (w164239 D hp hE).choose_spec.w332001 (F.span hj hE) (F'.span hj' hE)
theorem v296260 (hj : j ≤ n) (hE : w369767 E) :
    w530770 (w851296 W E) ((X j).up n E) = w530770 (w851296 W E) (low D n γ j E) :=
  (w164239 D hp hE).choose_spec.w332001 (.gen .top) (F.span hj hE)
theorem v930172 (F' : w889322 D γ' X') (hj : j ≤ n) (hE : w369767 E) :
    dist ((X j).up n E) ((X' j).up n E) = dist (low D n γ j E) (low D n γ' j E) := by
  refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
  rw [v758105, v758105, ← w206583, ← w206583, ← w206583, ← w206583, F.w360990 hp F hj hj hE,
    F'.w360990 hp F' hj hj hE, F.w360990 hp F' hj hj hE]
end w889322
theorem w543053 (hp : 7 ≤ p) (hE : w369767 E) {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, w485894 p (δ i))
    {x : W.M.F} (h : w623087 (w532075 W n E) x (w901719 D n δ E)) : w521195 x := by
  simpa using (w623087.w117678 hE (by omega) hδ h).1 0
theorem w889322.w228972 (hp : 7 ≤ p) (F : w889322 D γ X) (hj : j ≤ n) : w762319 ((X j).up n) := by
  refine w551233.w990687 hj ⟨F.eqv j, fun E hE => ?_⟩
  have := F.w305471 hp le_rfl hE
  rw [w916114] at this
  exact w543053 hp hE (w228020 F.w740982 j) this

theorem w458795 {η l : ℝ} (h : w080701.w478944 p η l) (hI : w247121 η l ⊆ v383305 p) (L : w057328 D η l) :
    w889322 D (w609296 η l) L.G where
  w740982 := w856684 η l
  span _ _ hj _ _ := .gen (.w324956 h hI L hj)
  eqv j := (L.good j).w228972.eqv
  unit j := (L.good j).unit
  sh _ _ _ i hj hj' hi := w681039 h L i hj hj' hi
theorem w990066 : w889322 D 0 fun _ _ => 0 where
  w740982 := w695525.w766684
  span _ _ _ _ hE := by rw [w715502 hE]; exact .zero
  eqv _ g _ _ := w834850 g
  unit _ _ _ _ := rfl
  sh _ _ _ _ _ _ _ _ _ _ := rfl
theorem w889322.smul (F : w889322 D γ X) (c : ℝ≥0) : w889322 D (c • γ) fun j E => c • X j E where
  w740982 := F.w740982.smul c
  span _ _ hj _ hE := by rw [w592035 hE F.w740982]; exact (F.span hj hE).smul c
  eqv j g E hE := by rw [smul_comm, F.eqv j g E hE]
  unit j β E hE := by simp only [F.unit j β E hE]
  sh n j j' i hj hj' hi := (F.sh n j j' i hj hj' hi).smul c
theorem w048162 {κ : ZMod (p ^ n)} {x x' y y' : w583508 W n} (hx : w762319 x) (hx' : w762319 x')
    (hxx : ∀ E, w369767 E → w521195 (x E ⊞₂ x' E)) (hy : Eqv y) (hy' : Eqv y')
    (s : w695525.w681938 κ x y) (s' : w695525.w681938 κ x' y') :
    w695525.w681938 κ (fun E => x E ⊞₂ x' E) fun E => y E ⊞₂ y' E := by
  intro E E' hE
  have swap : ∀ {L : w131897 → ZMod (p ^ n)}, w369767 (v908891 L E') →
      x L ⊞₂ x' L ⊞₂ (y E' ⊞₂ y' E') = x L ⊞₂ y E' ⊞₂ (x' L ⊞₂ y' E') := fun hL => by
    obtain ⟨u, u', ind⟩ := w250976.1 hL
    exact ((w986775 ind (hx.w252960 _ u) (hx'.w252960 _ u) (hxx _ u) (hx.eqv.v062926 u) (hx'.eqv.v062926 u)
      (hy.v062926 u') (hy'.v062926 u')).2.2).symm
  rw [swap (w695525.w089268 hE κ), s E E' hE, s' E E' hE, swap hE]
theorem w889322.box (hp : 7 ≤ p) (F : w889322 D γ X) (F' : w889322 D γ' X') :
    w889322 D (γ + γ') fun j E => X j E ⊞₂ X' j E where
  w740982 := F.w740982.add F'.w740982
  span _ _ hj _ hE := by rw [w782709 hE F.w740982 F'.w740982]; exact (F.span hj hE).box (F'.span hj hE)
  eqv j g E hE := by rw [w497732, F.eqv j g E hE, F'.eqv j g E hE]
  unit j β E hE := by simp only [F.unit j β E hE, F'.unit j β E hE]
  sh n j j' i hj hj' hi := w048162 (F.w228972 hp hj) (F'.w228972 hp hj) (fun E hE => by
      have w305471 := (w164239 D hp hE).choose_spec.w882150 ((F.span hj hE).box (F'.span hj hE))
      rw [← w782709 hE F.w740982 F'.w740982] at w305471
      exact w543053 hp hE (w228020 (F.w740982.add F'.w740982) j) w305471)
    (F.w228972 hp hj').eqv (F'.w228972 hp hj').eqv (F.sh n j j' i hj hj' hi) (F'.sh n j j' i hj hj' hi)
variable (D) in
theorem w287428 (hp : 7 ≤ p) (h : w727035 p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ' X, w889322 D γ' X ∧ w629832 p γ γ' < ε := by
  obtain ⟨k, η, l, c, hw, hd⟩ := w334356 hp h hε
  have L i := (w481693 (D := D) (hw i).1).some
  have sum : ∀ s : Finset (Fin k), ∃ X, w889322 D (∑ i ∈ s, c i • w609296 (η i) (l i)) X := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨_, w990066⟩
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ⟨_, ((w458795 (hw a).1 (hw a).2 (L a)).smul (c a)).box hp ih.choose_spec⟩
  exact ⟨_, _, (sum Finset.univ).choose_spec, hd⟩
end w357961.w534253.w357961.w560388.w558297
