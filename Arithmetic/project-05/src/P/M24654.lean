module

public import P.M99996

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w352282
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

abbrev w835325 (p j a b : ℕ) : w131897 → ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)) := v908891 (w694725 p j a) (w694725 p j b)
def w653931 (p j a b : ℕ) [Fact p.Prime] : w131897 → (Fin (j + 1) → ZMod p) × (Fin (j + 1) → ZMod p) :=
  Prod.map (w697364 p (j + 1)) (w697364 p (j + 1)) ∘ w835325 p j a b
def w112213 (W : w630197 p) (j m m' : ℕ) : W.M.F :=
  w654201 W (w112442 p j 0 1 ∪ w112442 p j m m') (w835325 p j 0 1) (w835325 p j m m')
def w489722 (W : w630197 p) (j m m' : ℕ) : W.M.F :=
  w654201 W (w112442 p j 0 1 ∪ w112442 p j m m') (w653931 p j 0 1) (w653931 p j m m')
def w964575 (j : ℕ) (θ : ℝ≥0) (u : W.M.F) (i : ℕ) : W.M.F := u ⊞₂ θ • w112213 W j (2 * i + 2) (2 * i + 3)
def w106172 (W : w630197 p) (j : ℕ) : W.M.F := w532075 W (j + 1) (w694725 p j 0) ⊞₂ w532075 W (j + 1) (w694725 p j 1)

theorem w183347 {a b : ℕ} (h : a ≠ b) : v893965 (w112442 p j a b) (w653931 p j a b) :=
  (w928487 h).v754893 ((w697364 p (j + 1)).prodCongr (w697364 p (j + 1))).bijective
theorem w165895 (D : v873289 W) (γ γ' : ℕ → ℝ → ℝ≥0) (a b : ℕ) : w668941 (w750049 D γ) (w750049 D γ') (w653931 p j a b) =
    w901719 D (j + 1) γ (w694725 p j a) ⊞₂ w901719 D (j + 1) γ' (w694725 p j b) := by
  rw [w668941, w750049, w750049]
  congr 2 <;> exact funext fun ω => (w697364 p (j + 1)).symm_apply_apply _
omit [Fact p.Prime] in
theorem w506833 {a b d : ℕ} (ha : a < d) (hb : b < d) : w112442 p j a b ⊆ w490805 (p ^ (j + 1)) w509575 d :=
  Finset.union_subset (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 ha)))
    (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 hb)))
theorem w082672 {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {e e' : w131897 → Γ} (h : w369767 (v908891 e e')) :
    w369767 (v908891 (fun ω => e ω + e' ω) e') :=
  let ⟨u, u', i⟩ := w250976.1 h
  have sh := Indep.w381272 u i fun z => Equiv.addRight z
  w250976.2 ⟨sh.1, u', sh.2⟩

variable [W.IsDense] {d : ℕ} {Ξ w264715 : W.M.F}
theorem v977017.w558460 (R : v977017 W j d Ξ w264715) {a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    w560912.w746031 Ξ w264715 (w851296 W (v132842 1 1 (w694725 p j a) (w694725 p j b))) := by
  obtain ⟨D⟩ := w480219 (W := W)
  have u := (w250976.1 (w500738 one_ne_zero 1 (w928487 (p := p) (j := j) hab).w405995)).1
  rw [← w918709 (D := D) u]
  refine R.w117678 D _ (fun _ => w485894.const 1) _ u fun i hi ω ω' e => ?_
  rw [w531014 _ _ _ _ hi]
  exact congrArg₂ (fun x y => 1 * x + 1 * y) (congrFun e ⟨a, ha⟩) (congrFun e ⟨b, hb⟩)

omit [W.IsDense] in
theorem v977017.w367966 (R : v977017 W j d Ξ w264715) (D : v873289 W) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, w485894 p (γ i)) {a : ℕ}
    (ha : a < d) : w560912.w746031 Ξ w264715 (w901719 D (j + 1) γ (w694725 p j a)) :=
  R.w117678 D γ hγ _ (w288083 a).w405995 fun _ _ _ _ e => congrFun e ⟨a, ha⟩

theorem v977017.w285349 (R : v977017 W j d Ξ w264715) (hp : 3 ≤ p) {a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    w623087 Ξ (w851296 W fun ω => w694725 p j a ω + w694725 p j b ω) (w851296 W (v132842 1 1 (w694725 p j a) (w694725 p j b))) := by
  have g := w928487 (p := p) (j := j) hab
  have on : ∀ {Z : w131897 → ZMod (p ^ (j + 1))}, w704569 Z (w835325 p j a b) → w964890 (w112442 p j a b) (w851296 W Z) := fun f =>
    g.w658189 ((w866599 (g.w405995.1.w966344 f)).mono f)
  exact (R.two a ha b hb hab _ _ (on (w733382 (w835325 p j a b) fun x => x.1 + x.2))
    (on (w733382 (w835325 p j a b) fun x => (w697364 p _).symm (1 • w697364 p _ x.1 + 1 • w697364 p _ x.2)))).trans
    (w513883 hp g.w405995)

theorem v977017.w380995 (R : v977017 W j d Ξ w264715) (hp : 3 ≤ p) {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m' ∧ m ≠ m') (hd : m < d ∧ m' < d)
    {u b : W.M.F} (hu : v050344 (w835325 p j 0 1) u) (hb : v050344 (w835325 p j 0 1) b) (w091031 : w560912.w746031 Ξ w264715 b)
    (w305471 : w623087 (w106172 W j) u b) (θ : ℝ≥0) :
    w623087 Ξ (u ⊞₂ θ • w112213 W j m m') (b ⊞₂ θ • w489722 W j m m') ∧ w560912.w746031 Ξ w264715 (b ⊞₂ θ • w489722 W j m m') := by
  have g₀ := w928487 (p := p) (j := j) zero_ne_one
  have g₁ := w928487 (p := p) (j := j) hm.2.2
  have w821279 : Disjoint (w112442 p j 0 1) (w112442 p j m m') := w288986 (by omega)
  have g := g₀.v908891 g₁ w821279
  have cone := w543049 R.w224517
  let A : w131897 → _ := fun ω => w835325 p j 0 1 ω + w835325 p j m m' ω
  let A' : w131897 → _ := fun ω => w653931 p j 0 1 ω + w653931 p j m m' ω
  obtain ⟨w871664, -, iA⟩ := w250976.1 (w082672 (w160262 g.w405995))
  obtain ⟨w318793, -, w816853⟩ := w250976.1 (w082672 (w160262 ((w183347 zero_ne_one).v908891 (w183347 hm.2.2) w821279).w405995))
  simp only [add_comm (w835325 p j m m' _)] at w871664 iA
  simp only [add_comm (w653931 p j m m' _)] at w318793 w816853
  replace w816853 : Indep A' (w835325 p j 0 1) := w816853.mono (fun _ _ e => e) fun _ _ e =>
    ((w697364 p (j + 1)).prodCongr (w697364 p (j + 1))).injective e
  have eA := w878789 (W := W) (w477848 w871664).2.2
  have w918499 : w369767 (v908891 (v132842 1 1 (w694725 p j 0) (w694725 p j m)) (v132842 1 1 (w694725 p j 1) (w694725 p j m'))) := by
    convert w318793.comp (w546029 ((w697364 p (j + 1)).symm.prodCongr (w697364 p (j + 1)).symm)) using 1
    funext ω
    simp [v132842, w653931]
  have eB := w878789 (W := W) (w250976.1 w918499).2.2
  have w062442 : w851296 W A' = w851296 W (v132842 1 1 (w694725 p j 0) (w694725 p j m)) ⊞₂ w851296 W (v132842 1 1 (w694725 p j 1) (w694725 p j m')) := by
    rw [← eB.1]
    refine w715882 (fun ω ω' e => ?_) fun ω ω' e => ?_ <;> simpa [A', v132842, w653931] using e
  have k₀ := R.w558460 (a := 0) (by omega) hd.1 (by omega)
  have k₁ := R.w558460 (a := 1) (by omega) hd.2 (by omega)
  have w500368 : w560912.w746031 Ξ w264715 (θ • w851296 W A') := cone.smul θ _ (w062442 ▸ cone.box _ k₀ _ k₁)
  have n746359 : w623087 Ξ (w851296 W A) (w851296 W A') := by
    rw [w062442, show w851296 W A = _ from eA.1]
    exact (w885876 R.w224517 k₀ k₁ (R.w285349 hp (by omega) hd.1 (by omega)) (R.w285349 hp (by omega) hd.2 (by omega))).2
      (eB.2.trans eA.2.symm).le
  have nu : w623087 Ξ u b := by
    rw [w623087, R.two 0 (by omega) 1 (by omega) zero_ne_one _ _ (g₀.w658189 hu) (g₀.w658189 hb)]
    exact w305471
  have n₁ : w623087 Ξ (u ⊞₂ θ • w851296 W A) (b ⊞₂ θ • w851296 W A') := (w885876 R.w224517 w091031 w500368 nu (w266286 n746359 θ)).2 (by
    rw [w659468, w659468, w044525, w044525 u, w145035 iA (w386961 w871664.1) (w866599 w871664.1) hu,
      w145035 w816853 (w386961 w318793.1) (w866599 w318793.1) hb])
  set B := w036615.v114596 (w112442 p j 0 1 ∪ w112442 p j m m')
  have w427552 : w704569 A (v908891 (w835325 p j 0 1) (w835325 p j m m')) := w733382 (v908891 _ _) fun x => x.1 + x.2
  have w617631 : w704569 A' (v908891 (w835325 p j 0 1) (w835325 p j m m')) :=
    w733382 (v908891 _ _) fun x => Prod.map (w697364 p _) (w697364 p _) x.1 + Prod.map (w697364 p _) (w697364 p _) x.2
  have ou : B.w662836 u := w576648 g.is (hu.mono (w918754 _ _))
  have w557745 : B.w662836 b := w576648 g.is (hb.mono (w918754 _ _))
  have w657810 : B.w662836 (w851296 W A) := w576648 g.is ((w866599 w871664.1).mono w427552)
  have w050148 : B.w662836 (w851296 W A') := w576648 g.is ((w866599 w318793.1).mono w617631)
  have w292208 : w560912.w746031 Ξ w264715 (B.v480196 W) := by
    rw [w953222]
    exact R.neg _ (Finset.union_subset (w506833 (by omega) (by omega)) (w506833 hd.1 hd.2))
  have kt : w560912.w746031 Ξ w264715 (B.top W) := by
    obtain ⟨D⟩ := w480219 (W := W)
    have w507001 : ∀ a < d, w560912.w746031 Ξ w264715 (w851296 W (w694725 p j a)) := fun a ha =>
      w918709 (D := D) (w288083 (p := p) (j := j) a).w405995 ▸ R.w367966 D (fun _ => w485894.const 1) ha
    rw [g.is.top, (w878789 (g₀.v255836 g₁ w821279)).1, (w878789 (w250976.1 g₀.w405995).2.2).1,
      (w878789 (w250976.1 g₁.w405995).2.2).1]
    exact cone.box _ (cone.box _ (w507001 0 (by omega)) _ (w507001 1 (by omega))) _ (cone.box _ (w507001 m hd.1) _ (w507001 m' hd.2))
  have k₂ := cone.box _ w091031 _ w500368
  rw [w112213, w489722, w654201, w654201, ← w953222, w099452 ou w657810, w099452 w557745 w050148]
  refine ⟨(w885876 R.w224517 k₂ (cone.smul θ _ w292208) n₁ (w269777 _ _)).2 ?_, cone.box _ k₂ _ (cone.smul θ _ w292208)⟩
  have h₁ := w664046 (x := u ⊞₂ θ • w851296 W A) R.w224517 k₂ kt
  have h₂ : _ + _ = _ := w044284 ((w607628 B).1.box _ ou _ ((w607628 B).1.smul θ _ w657810))
  have h₃ : _ + _ = _ := w044284 ((w607628 B).1.box _ w557745 _ ((w607628 B).1.smul θ _ w050148))
  rw [n₁, zero_mul, add_zero] at h₁
  rw [w659468, w659468]
  exact mul_le_mul_of_nonneg_left (by linarith) θ.2

omit [W.IsDense] in
theorem w304570 {u : W.M.F} (hu : v050344 (w835325 p j 0 1) u) (θ : ℝ≥0) (i : ℕ) :
    w964890 (w112442 p j 0 1 ∪ w112442 p j (2 * i + 2) (2 * i + 3)) (w964575 j θ u i) :=
  (w070183 _).1.box _ (((w928487 zero_ne_one).w658189 hu).mono Finset.subset_union_left) _
    ((w070183 _).1.smul θ _
      (w362617 (w928487 zero_ne_one) (w928487 (by omega)) (w288986 (by omega))))

theorem v645221 (D : v873289 W) (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, w485894 p (γ i)) (hγ' : ∀ i, w485894 p (γ' i))
    (θ : ℝ≥0) {u ξ : W.M.F} (hu : v050344 (w835325 p j 0 1) u)
    (w305471 : w623087 (w106172 W j) u (w901719 D (j + 1) γ (w694725 p j 0) ⊞₂ w901719 D (j + 1) γ' (w694725 p j 1)))
    (hξ : ξ = w901719 D (j + 1) (γ - fun _ _ => θ) (w694725 p j 0) ⊞₂ w901719 D (j + 1) (γ' - fun _ _ => θ) (w694725 p j 1)) :
    ∃ C : ℝ, ∀ m N : ℕ, ∃ r, 0 ≤ r ∧ w225675 (w199037 (fun i => w964575 j θ u (m + i)) N) ^ 2 + r ^ 2 ≤ w225675 ξ ^ 2 + C / (N + 1) ∧
      ∀ x, w964890 (w112442 p j 0 1) x →
        w831518 (w106172 W j) x ξ ≤ dist x (w199037 (fun i => w964575 j θ u (m + i)) N) + r + √(C / (N + 1)) := by
  have g₀ := w928487 (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, -⟩ := w250976.1 g₀.w405995
  have data := (w419344 (n := j + 1) D hγ θ).w668941 (w419344 (n := j + 1) D hγ' θ)
  have pos : ∀ {γ : ℕ → ℝ → ℝ≥0}, (∀ i, w485894 p (γ i)) → ∀ i, w485894 p ((γ - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun hγ i => (hγ i).v121055 measurable_const
  have low : ∀ {γ : ℕ → ℝ → ℝ≥0}, (∀ i, w485894 p (γ i)) → ∀ i, w485894 p ((γ ⊓ fun _ _ => θ) i) :=
    fun hγ i => (hγ i).min measurable_const
  have split : ∀ γ : ℕ → ℝ → ℝ≥0, (γ - fun _ _ => θ) + (γ ⊓ fun _ _ => θ) = γ := fun γ => by
    funext i μ
    exact tsub_add_min
  have w798017 : v050344 (w835325 p j 0 1) ξ := hξ ▸ w297391 (w309439 (pos hγ)).eqv (w309439 (pos hγ')).eqv g₀.w405995
  have w779527 := (w543219 D (pos hγ) (pos hγ') (low hγ) (low hγ') g₀.w405995).1
  rw [split, split, ← hξ, ← w165895 D (γ ⊓ _)] at w779527
  have hip : θ * w530770 ξ (w851296 W (w653931 p j 0 1)) ≤
      w530770 ξ (w668941 (w750049 D (γ ⊓ fun _ _ => θ)) (w750049 D (γ' ⊓ fun _ _ => θ)) (w653931 p j 0 1)) := by
    have one : ∀ {γ : ℕ → ℝ → ℝ≥0}, (∀ i, w485894 p (γ i)) → ∀ {L : w131897 → ZMod (p ^ (j + 1))}, w369767 L →
        w530770 (w901719 D _ (γ - fun _ _ => θ) L) (w901719 D _ (fun _ _ => θ) L) =
          w530770 (w901719 D _ (γ - fun _ _ => θ) L) (w901719 D _ (γ ⊓ fun _ _ => θ) L) := fun {γ} hγ L hL => by
      rw [(w625531 (pos hγ) (fun _ => w485894.const θ) 1 hL).2.2, (w625531 (pos hγ) (low hγ) 1 hL).2.2]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (funext fun μ => ?_)
      rcases le_total (γ i μ) θ with h | h <;> simp [h, tsub_eq_zero_of_le]
    rw [← w659468, w715882 (Z := w653931 p j 0 1) (Z' := w835325 p j 0 1) (w733382 _ _) fun _ _ e =>
        ((w697364 p (j + 1)).prodCongr (w697364 p (j + 1))).injective e,
      (w878789 (w250976.1 g₀.w405995).2.2).1, w658576, ← w225049 D θ u₀, ← w225049 D θ u₁, w165895, hξ,
      (w543219 D (pos hγ) (pos hγ') (low hγ) (low hγ') g₀.w405995).2,
      (w543219 D (pos hγ) (pos hγ') (fun _ => w485894.const θ) (fun _ => w485894.const θ) g₀.w405995).2,
      one hγ u₀, one hγ' u₁]
  refine ⟨w225675 (w668941 (w750049 D ((fun _ _ => θ) - γ)) (w750049 D ((fun _ _ => θ) - γ')) (w653931 p j 0 1)) ^ 2, fun m N => ?_⟩
  obtain ⟨Ξ, w264715, R⟩ := w996925 W j (2 * (m + N) + 4)
  obtain ⟨b₁, b₂⟩ := data.w199037 (w183347 zero_ne_one) (J := fun i => w112442 p j (2 * (m + i) + 2) (2 * (m + i) + 3))
    (fun i => w183347 (by omega)) (fun i => w288986 (by omega)) (fun i i' h => w288986 (by omega))
    (w798017.mono fun _ _ e => ((w697364 p (j + 1)).prodCongr (w697364 p (j + 1))).injective e) hip N
  rw [← w779527] at b₁ b₂
  have cone := w543049 R.w224517
  have step := fun i => R.w380995 hp (m := 2 * (m + min i N) + 2) (m' := 2 * (m + min i N) + 3) (by omega)
    (by omega) hu (w297391 (w309439 hγ).eqv (w309439 hγ').eqv g₀.w405995)
    (cone.box _ (R.w367966 D hγ (by omega)) _ (R.w367966 D hγ' (by omega))) w305471 θ
  have d3 := w778117 R.w224517 (fun i => (step i).2) (fun i => (step i).1) N
  rw [w632751 (v := fun i => w964575 j θ u (m + i)) fun i hi => by rw [min_eq_left hi, w964575],
    w632751 (u := fun i => _ ⊞₂ θ • w489722 W j _ _) fun i hi => by rw [min_eq_left hi]] at d3
  refine ⟨_, w794165 _ _ _, d3.trans b₁, fun x hx => ?_⟩
  rw [w106172, ← R.two 0 (by omega) 1 (by omega) zero_ne_one _ _ hx (g₀.w658189 w798017), add_assoc]
  exact (w436754 _ _ _ _).trans (add_le_add (w710531 _ _ _) ((w436754 _ _ _ _).trans
    (add_le_add le_rfl ((w710531 _ _ _).trans (Real.le_sqrt_of_sq_le b₂)))))

end w357961.w080701.w352282
