import P.M02216
import P.M10249
import P.M72093

set_option autoImplicit false
noncomputable section
namespace w299695.U.w369628
open w810138 Matrix MvPolynomial w434710
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j M : ℕ}

theorem v563462 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hP.degree_eq_sum_deg_support hm]
  ring

theorem w601054 {σ τ : Type} (x : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (P : MvPolynomial σ ℂ) :
    eval x (aeval f P) = eval (fun i => eval x (f i)) P := eval₂Hom_bind₁ _ _ _ _

theorem w042137 {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} (h : F.v556251 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ a => a.1

theorem v815322 (f : w409063) (lv : v080436 g M) {W : Set (w300491 g)} (hW : Sub M W) {K : Set ℂ} {w : ℕ} {ω : ℝ}
    (h : w239815 K M w ω W) : w293545 M W ≤ w := by
  have w457948 := f.w505413 g M _ lv.1
  obtain ⟨τ, hτ⟩ := hW.2.1
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (w457948.ne τ (w042137 hW.1 hτ))
  have e : w293545 M W = _ := (f.w602140 _ _ _ _ _ w457948).2 W c₀ hW ⟨τ, hτ, h0⟩
  by_contra k
  obtain ⟨i, hi⟩ := ((f.w294458 _ _ (((f.w227671 _ _ _ _ _ w457948).2 c₀).1 W hW ⟨τ, hτ, h0⟩).1).1 (w + 1)).1 (by omega)
  obtain ⟨-, P, -, P0, ⟨⟨n, -, hn⟩, -⟩, z⟩ := h (Fin.cons c₀ i)
  have ev : ∀ x : Fin (w + 2) → ℂ, x 0 ≠ 0 → eval (fun a => x a.succ / x 0)
      (aeval (Fin.cons 1 X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) = (x 0)⁻¹ ^ n * eval x P := fun x x0 => by
    rw [w601054, ← v563462 hn]
    congr 2
    funext a
    refine Fin.cases ?_ (fun a => ?_) a
    · simp [x0]
    · simp [div_eq_inv_mul]
  have w828684 := hi (aeval (Fin.cons 1 X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) (by
    rw [F.w255389, mem_vanishingIdeal_iff]
    rintro _ ⟨σ, ⟨a, b⟩, rfl⟩
    rw [aeval_eq_eval, eval_rename]
    exact (ev (w814753 M σ ∘ Fin.cons c₀ i) b).trans (by rw [z σ a, mul_zero]))
  refine mul_ne_zero (X_ne_zero (0 : Fin (w + 2))) P0 (MvPolynomial.funext fun x => ?_)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_left]
  intro x0
  have := ev x x0
  rw [w828684, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (inv_ne_zero x0))

theorem w546262 {σ τ : Type} (c : σ → τ) {P : MvPolynomial σ ℂ} (h : ∀ m, P.coeff m ∈ w276576) (m) :
    (rename c P).coeff m ∈ w276576 := by
  choose q hq using h
  have : P = MvPolynomial.map (Rat.castHom ℂ) (∑ m ∈ P.support, monomial m (q m)) := by simp [map_monomial, hq]
  rw [this, ← map_rename, coeff_map]
  exact ⟨_, rfl⟩

theorem w215508 {α : Type} {V : Set α} {τ : Fin j → α} (h : ∀ i, τ i ∈ V) (i : Fin j) {x : α} (hx : x ∈ V) (l : Fin j) :
    Function.update τ i x l ∈ V := by
  rw [Function.update_apply]
  split_ifs
  exacts [hx, h l]

theorem w367446 (w683382 : w554999) {P : MvPolynomial (w529675 (j * g) M) ℂ} {k : ℕ} (hP : P.IsHomogeneous k) {τ : Fin j → w300491 g}
    (h : ∀ i, τ i ∈ w499241 g) (i : Fin j) : ∃ Q : MvPolynomial (w529675 g M) ℂ, Q.IsHomogeneous k ∧
      ∀ x ∈ w499241 g, eval (w814753 M x) Q = eval (w814753 M (w283160 (Function.update τ i x))) P := by
  refine ⟨aeval (fun c => C (∏ l ∈ Finset.univ.erase i, w814753 M (τ l) (c ∘ Sum.map (v276258 l) (v276258 l))) *
    X (c ∘ Sum.map (v276258 i) (v276258 i))) P, by
      simpa only [one_mul] using hP.aeval _ fun c => isHomogeneous_C_mul_X _ _, fun x hx => ?_⟩
  rw [w601054]
  congr 2
  funext c
  rw [((w683382 g j).1 _ (w215508 h i hx)).2, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self, map_mul,
    eval_C, eval_X]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])

theorem both {V : Set (w300491 g)} (hV : Sub M V) {P Q : MvPolynomial (w529675 g M) ℂ} {k l : ℕ} (hP : P.IsHomogeneous k)
    (hQ : Q.IsHomogeneous l) {a b : w300491 g} (ha : a ∈ V) (hb : b ∈ V) (pa : eval (w814753 M a) P ≠ 0)
    (w477336 : eval (w814753 M b) Q ≠ 0) : ∃ x ∈ V, eval (w814753 M x) P ≠ 0 ∧ eval (w814753 M x) Q ≠ 0 := by
  have cl : ∀ {P : MvPolynomial (w529675 g M) ℂ} {k : ℕ}, P.IsHomogeneous k →
      v556251 (w500648 M) {τ ∈ w499241 g | eval (w814753 M τ) P = 0} := fun {P k} h =>
    ⟨{fun τ => eval (w814753 M τ) P}, Set.singleton_subset_iff.2 ⟨k, P, h, fun _ => trivial, rfl⟩, by simp⟩
  by_contra hn
  rcases hV.2.2 _ _ (cl hP) (cl hQ) (fun x hx => by
    by_cases e : eval (w814753 M x) P = 0
    · exact Or.inl ⟨w042137 hV.1 hx, e⟩
    · exact Or.inr ⟨w042137 hV.1 hx, by_contra fun e' => hn ⟨x, hx, e, e'⟩⟩) with h | h
  exacts [pa (h ha).2, w477336 (h hb).2]

def w070671 (V : Set (w300491 g)) (P : MvPolynomial (w529675 (j * g) M) ℂ) : Prop :=
  ∃ τ : Fin j → w300491 g, (∀ i, τ i ∈ V) ∧ eval (w814753 M (w283160 τ)) P ≠ 0

theorem w070671.mul (w683382 : w554999) {V : Set (w300491 g)} (hV : Sub M V) {P Q : MvPolynomial (w529675 (j * g) M) ℂ} {k l : ℕ}
    (hP : P.IsHomogeneous k) (hQ : Q.IsHomogeneous l) (p : w070671 V P) (q : w070671 V Q) : w070671 V (P * Q) := by
  have key : ∀ s : Finset (Fin j), ∃ a b : Fin j → w300491 g, (∀ i, a i ∈ V) ∧ (∀ i, b i ∈ V) ∧
      eval (w814753 M (w283160 a)) P ≠ 0 ∧ eval (w814753 M (w283160 b)) Q ≠ 0 ∧ ∀ i ∈ s, a i = b i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a, a1, a2⟩ := p
      obtain ⟨b, w747348, w583709⟩ := q
      exact ⟨a, b, a1, w747348, a2, w583709, by simp⟩
    | insert i s _ ih =>
      obtain ⟨a, b, a1, w747348, a2, w583709, e⟩ := ih
      obtain ⟨P', p1, p2⟩ := w367446 w683382 hP (fun i => w042137 hV.1 (a1 i)) i
      obtain ⟨Q', w087246, w105579⟩ := w367446 w683382 hQ (fun i => w042137 hV.1 (w747348 i)) i
      obtain ⟨x, hx, x1, w838305⟩ := both hV p1 w087246 (a1 i) (w747348 i)
        (by rwa [p2 _ (w042137 hV.1 (a1 i)), Function.update_eq_self])
        (by rwa [w105579 _ (w042137 hV.1 (w747348 i)), Function.update_eq_self])
      refine ⟨_, _, w215508 a1 i hx, w215508 w747348 i hx, p2 x (w042137 hV.1 hx) ▸ x1, w105579 x (w042137 hV.1 hx) ▸ w838305, fun l hl => ?_⟩
      simp only [Function.update_apply]
      split_ifs with h
      exacts [rfl, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, b, a1, -, a2, w583709, e⟩ := key Finset.univ
  obtain rfl : a = b := funext fun i => e i (Finset.mem_univ i)
  exact ⟨a, a1, by rw [map_mul]; exact mul_ne_zero a2 w583709⟩

theorem w754899 (w683382 : w554999) {V : Set (w300491 g)} (hV : Sub M V) (D : ℕ) (t : Finset (Set (w300491 (j * g))))
    (h : ∀ W ∈ t, ∃ P, w042895 Set.univ D P ∧ w070671 V P ∧ ∀ T ∈ W, eval (w814753 M T) P = 0) :
    ∃ (Θ : MvPolynomial (w529675 (j * g) M) ℂ) (k : ℕ), k ≤ t.card * D ∧ Θ.IsHomogeneous k ∧ w070671 V Θ ∧
      ∀ W ∈ t, ∀ T ∈ W, eval (w814753 M T) Θ = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hV.2.1
    exact ⟨1, 0, Nat.zero_le _, isHomogeneous_one _ _, ⟨fun _ => x, fun _ => hx, by simp⟩, by simp⟩
  | insert W t hW ih =>
    obtain ⟨Θ, k, a1, a2, a3, w560602⟩ := ih fun W' m => h W' (Finset.mem_insert_of_mem m)
    obtain ⟨P, ⟨⟨l, w747348, w583709⟩, -⟩, w462446, w810668⟩ := h W (Finset.mem_insert_self _ _)
    refine ⟨Θ * P, k + l, by rw [Finset.card_insert_of_notMem hW, add_mul, one_mul]; omega, a2.mul w583709,
      a3.mul w683382 hV a2 w583709 w462446, fun W' m T hT => ?_⟩
    rw [map_mul]
    rcases Finset.mem_insert.1 m with rfl | m
    · rw [w810668 T hT, mul_zero]
    · rw [w560602 W' m T hT, zero_mul]

theorem w694028 (w683382 : w554999) {V : Set (w300491 g)} (hV : Sub M V) {Θ : MvPolynomial (w529675 (j * g) M) ℂ} {k D : ℕ} (hk : k ≤ D)
    (hΘ : Θ.IsHomogeneous k) (nz : w070671 V Θ) (z : ∀ W : Fin j → Set (w300491 g), (∀ i, Sub M (W i) ∧ W i ⊆ V ∧
      w309973 M (W i) < w309973 M V) → ∀ τ : Fin j → w300491 g, (∀ i, τ i ∈ W i) → eval (w814753 M (w283160 τ)) Θ = 0) : w547341 M D V := by
  by_contra hn
  have key : ∀ s : Finset (Fin j), ∃ a : Fin j → w300491 g, (∀ i, a i ∈ V) ∧ eval (w814753 M (w283160 a)) Θ ≠ 0 ∧
      ∀ i ∈ s, ∃ W, (Sub M W ∧ W ⊆ V ∧ w309973 M W < w309973 M V) ∧ a i ∈ W := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a, a1, a2⟩ := nz
      exact ⟨a, a1, a2, by simp⟩
    | insert i s _ ih =>
      obtain ⟨a, a1, a2, e⟩ := ih
      obtain ⟨Q, w087246, w105579⟩ := w367446 w683382 hΘ (fun i => w042137 hV.1 (a1 i)) i
      by_contra hc
      refine hn ⟨Q, ⟨⟨k, hk, w087246⟩, fun _ => trivial⟩, ⟨a i, a1 i, by
        rwa [w105579 _ (w042137 hV.1 (a1 i)), Function.update_eq_self]⟩, fun W w247127 w187560 w850106 x hx => by_contra fun x0 =>
          hc ⟨_, w215508 a1 i (w187560 hx), w105579 x (w042137 hV.1 (w187560 hx)) ▸ x0, fun l hl => ?_⟩⟩
      rw [Function.update_apply]
      split_ifs with h
      exacts [⟨W, ⟨w247127, w187560, w850106⟩, hx⟩, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, -, a2, e⟩ := key Finset.univ
  choose W w247127 w187560 using fun i => e i (Finset.mem_univ i)
  exact a2 (z W w247127 a w187560)

theorem w920557 (f : w409063) (lv : v080436 g M) {Z P : Set (w300491 g)} {b : ℕ} (hb : ∀ W, Sub M W → W ⊆ Z → w293545 M W ≤ b)
    (hP : Sub M P) (s : P ⊆ Z) : ∃ W, w348806 M Z W ∧ P ⊆ W ∧ w309973 M W ≤ w309973 M P := by
  have n1 := (f.w398042 _ _ _ (f.w602140 _ _ _ _ _ (f.w505413 g M _ lv.1)).1).2.2.2.2
  have w236842 : BddAbove {n | ∃ W, (Sub M W ∧ W ⊆ Z ∧ P ⊆ W ∧ w309973 M W ≤ w309973 M P) ∧ w293545 M W = n} :=
    ⟨b, by rintro _ ⟨W, w, rfl⟩; exact hb W w.1 w.2.1⟩
  obtain ⟨W, w, e⟩ := Nat.sSup_mem (by exact ⟨_, P, ⟨hP, s, subset_rfl, le_rfl⟩, rfl⟩) w236842
  refine ⟨W, ⟨w.1, w.2.1, fun W' a b c => lt_of_not_ge fun d => ?_⟩, w.2.2⟩
  have h1 : w293545 M W < w293545 M W' := (n1 W w.1).2 W' a b
  have h2 := le_csSup w236842 ⟨W', ⟨a, c, w.2.2.1.trans b.1, d.trans w.2.2.2⟩, rfl⟩
  omega

theorem w500135 (f : w409063) (lv : v080436 g M) {K : Subfield ℂ} (hK : IsAlgClosed K) {p : w300491 g} (hp : p ∈ w499241 g) :
    Sub M (F.v807956 (w499241 g) (w814753 M) K p) ∧ F.v807956 (w499241 g) (w814753 M) K p ⊆ w245002 M p ∧
      ∀ W, p ∈ W → W ⊆ F.v807956 (w499241 g) (w814753 M) K p → w309973 M W = sd p - w293545 M W := by
  have w457948 := f.w505413 g M _ lv.1
  have sp := f.w137507 g M _ lv.1 lv.2
  obtain ⟨a, b⟩ := (f.w913482 _ _ _ _ _ _ _ _ _ w457948 sp).2.1 K hK p hp
  refine ⟨((f.w508321 _ _ _ _ _ w457948).2 (sp.sub _ sp.top).2 K hK p hp).1, a, fun W x y => ?_⟩
  rw [← ((f.w777933 g M _ lv.1).2.2 p hp).2.1]
  exact b W x y

theorem w623987 (f : w409063) (lv : v080436 g M) {W : Set (w300491 g)} (hW : Sub M W) {p : w300491 g} (hp : p ∈ W) :
    (sd p : ℤ) - w293545 M W ≤ w309973 M W := by
  have w457948 := f.w505413 g M _ lv.1
  obtain ⟨a, b, -⟩ := (f.w777933 g M _ lv.1).2.2 p (w042137 hW.1 hp)
  obtain ⟨S, s1, s2, w624511⟩ := Nat.sInf_mem (s := {n | ∃ S, w733592 (w006465 g M) S ∧ W ⊆ S ∧ dim (w500648 M) S = n})
    ⟨_, _, (f.w137507 g M _ lv.1 lv.2).top, w042137 hW.1, rfl⟩
  have : w293545 M (w245002 M p) ≤ w293545 M S := (f.w398042 _ _ _ (f.w602140 _ _ _ _ _ w457948).1).2.2.2.1 _ _ (a.2 ⟨s1, s2 hp⟩)
  rw [w309973, w316019, ← w624511, ← b]
  exact sub_le_sub_right (Nat.cast_le.2 this) _

theorem w238639 (f : w409063) (alg : w773193) (lv : v080436 g M) {V : Set (w300491 g)} {𝔩 : Lie g} {τ₀ q : w300491 g} (n : w496948 𝔩 τ₀)
    (hV : V ⊆ w059429 (w006465 g M) (v460018 𝔩 τ₀)) (hq : q ∈ v460018 𝔩 τ₀) :
    w309973 M V + w293545 M V + Module.finrank ℂ ↥(slice 𝔩 q ⊓ slice (v804134 q) q) ≤ sd q + w457948 𝔩 τ₀ := by
  obtain ⟨a1, a2, a3⟩ := (f.w223854 g 𝔩 τ₀ n).2.1 q hq
  obtain ⟨𝔥, w747348, w583709, -, w462446⟩ := (f.w978231 g q).2.2.1 𝔩 a1
  obtain ⟨c1, c2, -⟩ := (f.w978231 g q).2.1 𝔥 w747348
  rw [a2, c2] at w583709
  have := Nat.sInf_le (s := {n | ∃ S, w733592 (w006465 g M) S ∧ V ⊆ S ∧ dim (w500648 M) S = n})
    ⟨_, ((f.w777933 g M _ lv.1).1 _).2 ⟨𝔥, q, w747348, rfl⟩, fun x hx =>
      let ⟨γ, u, y, v, w⟩ := hV hx; ⟨γ, u, y, w583709 v, w⟩, ((alg g M _ lv.1).1 𝔥 q c1).2⟩
  rw [w309973, w316019, sub_add_cancel]
  omega

theorem w442403 (f : w409063) (alg : w773193) : w740106 := by
  intro w683382 up low gen cut g j M μ δ ω R V lv w517423 hR hM hω hj hV w312980 deg
  classical
  obtain ⟨K, K1, K2⟩ : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K := by
    haveI := w350316.w628283 ∅
    exact ⟨_, w350316.w963267 (Subfield.closure ((∅ : Finset ℂ) : Set ℂ)),
      w350316.w642057 _⟩
  have sV := w042137 hV.1
  obtain ⟨Z, w512847⟩ : ∃ Z, Z = {T ∈ w499241 (j * g) | ∀ P ∈ {P : MvPolynomial (w529675 (j * g) M) ℂ | w042895 w276576 δ P ∧
    ∀ T ∈ w283160 '' {τ : Fin j → w300491 g | ∀ i, τ i ∈ V}, eval (w814753 M T) P = 0}, eval (w814753 M T) P = 0} := ⟨_, rfl⟩
  obtain ⟨w802905, w538570, w179563⟩ := w312980 Z ⟨_, fun P h => h.1, w512847⟩
  have w517678 : ∀ W, Sub M W → W ⊆ Z → w293545 M W ≤ μ + j * w293545 M V := fun W a b => v815322 f w517423 a (K := w276576) (ω := δ) fun c => by
    obtain ⟨e, P, e1, P0, ⟨⟨n, n1, w570428⟩, cf⟩, z⟩ := deg c
    refine ⟨e, P, e1, P0, ⟨⟨n, n1, w570428⟩, cf⟩, fun T hT => ?_⟩
    rw [← eval_rename]
    exact (w512847.subset (b hT)).2 _ ⟨⟨⟨n, n1.trans (Nat.cast_le.1 e1), w570428.rename_isHomogeneous⟩, w546262 c cf⟩,
      fun T' h => by rw [eval_rename]; exact z T' h⟩
  obtain ⟨x, hx⟩ := hV.2.1
  have ex : ∃ k, ∃ 𝔩 τ, w496948 𝔩 τ ∧ V ⊆ w059429 (w006465 g M) (v460018 𝔩 τ) ∧ w457948 𝔩 τ = k := by
    obtain ⟨-, -, 𝔰, a, b, -⟩ := (f.w978231 g x).2.2.2 (sV hx)
    obtain ⟨c1, c2, -⟩ := (f.w978231 g x).2.1 𝔰 a
    exact ⟨_, 𝔰, x, c1, fun y hy => ⟨1, one_mem _, y, c2 ▸ b ▸ sV hy, (w115685 f.w586532 y).symm⟩, rfl⟩
  obtain ⟨𝔩, τ₀, n, hl, w568829⟩ := Nat.find_spec ex
  obtain ⟨p₀, g1, g2, -⟩ := gen g j M (fun _ => V) K lv w517423 K1 K2 fun _ => hV
  have lo := low g j M V p₀ _ lv hV (fun i => (g1 i).1) (fun w431854 τ a b => Nat.find_min' ex ⟨w431854, τ, a, b, rfl⟩)
    fun τ h => (w500135 f w517423 K2 ((w683382 g j).1 p₀ fun i => sV (g1 i).1).1).2.1 (g2 τ h)
  rw [← w568829] at lo
  obtain ⟨Θ, k, t1, t2, w823203, w748634⟩ := w754899 w683382 hV (E 1 R) (w802905.toFinset.filter fun W => w283160 p₀ ∉ W) fun W m => by
    obtain ⟨m1, w066881⟩ := Finset.mem_filter.1 m
    have w894543 := w802905.mem_toFinset.1 m1
    obtain ⟨𝒢, c1, c2⟩ := cut _ M ω R W w517423 hR hM hω w894543.1 (w179563 W w894543)
    by_contra hc
    refine w066881 (c2.superset ⟨((w683382 g j).1 p₀ fun i => sV (g1 i).1).1, fun P hP => by_contra fun P0 =>
      hc ⟨P, c1 P hP, ⟨p₀, fun i => (g1 i).1, P0⟩, fun T hT => (c2.subset hT).2 P hP⟩⟩)
  refine w694028 w683382 hV (t1.trans ?_) t2 w823203 fun W hW τ hτ => ?_
  · have : (w802905.toFinset.filter fun W => w283160 p₀ ∉ W).card ≤ R :=
      (Finset.card_filter_le _ _).trans ((Set.ncard_eq_toFinset_card _ w802905 ▸ w538570).trans hω)
    exact v791119 (k := 1) hR ((Le.mul (Le.v570375 (w718892 1 this)) (Le.v570375 le_rfl) : Le 1 _ _).mono)
  obtain ⟨p, h1, h2, h3⟩ := gen g j M W K lv w517423 K1 K2 fun i => (hW i).1
  have w119351 := fun i => (hW i).2.1 (h1 i).1
  have bp := ((w683382 g j).1 p fun i => sV (w119351 i)).1
  obtain ⟨d1, -, d2⟩ := w500135 f w517423 K2 bp
  obtain ⟨W', w247127, w187560, w850106⟩ := w920557 f w517423 w517678 d1 fun T hT => w512847.superset ⟨hT.1, fun P ⟨⟨⟨n, _, w570428⟩, cf⟩, z⟩ =>
    hT.2 _ ⟨n, P, w570428, fun m => let ⟨q, e⟩ := cf m; e ▸ SubfieldClass.ratCast_mem K q, rfl⟩ (z _ ⟨p, w119351, rfl⟩)⟩
  refine w748634 W' (Finset.mem_filter.2 ⟨w802905.mem_toFinset.2 w247127, fun m => ?_⟩) _ (w187560 (h2 τ hτ))
  choose γ _ q w087246 w105579 using fun i => hl (w119351 i)
  obtain ⟨γ', hγ⟩ := (w683382 g j).2.2 γ
  have e1 : sd (w283160 p) = sd (w283160 q) := by
    rw [funext w105579, ← hγ q fun i => (w087246 i).1]
    exact w401811 f.w586532 f.w888149 γ' ((w683382 g j).1 q fun i => (w087246 i).1).1
  have u := up g j 𝔩 τ₀ q n w087246
  have s1 : ∑ i, (Module.finrank ℂ ↥(slice 𝔩 (q i) ⊓ slice (v804134 (q i)) (q i)) + (w293545 M V + 1)) ≤
      ∑ i, (w293545 M (W i) + w457948 𝔩 τ₀) := Finset.sum_le_sum fun i _ => by
    have a := w238639 f alg lv n hl (w087246 i)
    have b := (w500135 f lv K2 (sV (w119351 i))).2.2 _ (h1 i).1 (h1 i).2
    have c := (hW i).2.2
    have d : sd (p i) = sd (q i) := by rw [w105579 i]; exact w401811 f.w586532 f.w888149 _ (w087246 i).1
    omega
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at s1
  have a := w623987 f w517423 w247127.1 m
  have b := w517678 W' w247127.1 w247127.2.1
  have c := d2 _ (by exact ⟨bp, fun _ _ h => h⟩) subset_rfl
  omega

end w299695.U.w369628
