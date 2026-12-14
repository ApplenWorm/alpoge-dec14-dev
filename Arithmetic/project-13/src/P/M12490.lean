import P.M78471

noncomputable section
namespace w439130.w906888.w565755
open w439130.w906888 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w617383 w234091 v663444)

theorem w072237 : w836408 := by
  intro p _ _ m A _ _ Z w512847
  have names : w080701.w369767 fun ω k =>
      w357546 (Function.Embedding.refl ℕ) (v663444 (w585325 A k) : w617383 p m) ω :=
    w080701.w188164.w029197 (Function.Embedding.refl ℕ) (1 : w234091 p m) (w585325 A)
  obtain ⟨g, hg⟩ := w080701.conj' names.1 w512847.1
      (w080701.w063112.w664926 names w512847)
  have ex : ∃ g : w354531, ∀ k, w205776 g (w357546 (Function.Embedding.refl ℕ)
      (v663444 (w585325 A k) : w617383 p m)) = Z k :=
    ⟨g, fun k => funext fun ω => congrFun (congrFun hg ω) k⟩
  intro k
  unfold v735729
  simp only [ex, ↓reduceDIte]
  exact ex.choose_spec k

end w439130.w906888.w565755

end

section

open scoped BigOperators
open Filter
noncomputable section
namespace w439130.w906888.w565755
open w357961.w080701 (w666990 w369767 w131897 w234091 v663444 w617383)

namespace w056589

variable {R : Type} [CommRing R] {A : Type} [Fintype A]

def w307392 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  LinearMap.id + ∑ k, (f k).smulRight (a k)

theorem w786098 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) :
    w307392 a f x = x + ∑ k, f k x • a k := by
  simp [w307392]

theorem w833069 {a b : A → (ℕ →₀ R)} {f : A → Module.Dual R (ℕ →₀ R)}
    (h : ∀ j k, f j (b k) = 0)
    (x : ℕ →₀ R) : w307392 a f (w307392 b f x) = w307392 (a + b) f x := by
  simp only [w786098, map_add, map_sum, map_smul, h, zero_smul, Finset.sum_const_zero,
      add_zero, Pi.add_apply,
    smul_add, Finset.sum_add_distrib]
  abel

theorem w971744 (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) : w307392 0 f x = x := by
  simp [w786098]

def w381272 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0) :
    (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) :=
  LinearEquiv.ofLinearMap (w307392 a f) (w307392 (-a) f)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, w833069 (fun j k => by simp [h]), add_neg_cancel,
          w971744]; rfl)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, w833069 h, neg_add_cancel, w971744]; rfl)

def w839806 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) : w666990 R :=
  ⟨w381272 a f h, hf.mono fun n hn => by simp [w381272, w786098, hn]⟩

theorem w025404 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (x : ℕ →₀ R) :
    (w839806 a f h hf).1 x = x + ∑ k, f k x • a k :=
  w786098 a f x

theorem w315949 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (ha : ∀ k, a k 0 = 0) (x : ℕ →₀ R) :
    (w839806 a f h hf).1 x 0 = x 0 := by
  rw [w025404]
  simp [ha]

theorem w945056 [DecidableEq A] (v : A → (ℕ →₀ R)) (ψ : A → Module.Dual R (ℕ →₀ R)) (c : A → ℕ)
    (hc : Function.Injective c) (hc0 : ∀ k, c k ≠ 0) (w961853 : ∀ k, v k 0 = 0)
    (w774950 : ∀ j, ψ j (Finsupp.single 0 1) = 0) (hvc : ∀ j k, v j (c k) = 0)
    (w363611 : ∀ j k, ψ j (Finsupp.single (c k) 1) = 0) (hd : ∀ j k, ψ j (v k) = if j = k then 1 else 0)
    (hfin : ∀ᶠ n in atTop, ∀ k, ψ k (Finsupp.single n 1) = 0) :
    ∃ g : w666990 R, (∀ x, g.1 x 0 = x 0) ∧ g.1 (Finsupp.single 0 1) = Finsupp.single 0 1 ∧
      ∀ k, g.1 (Finsupp.single (c k) 1) = v k := by
  let f : A → Module.Dual R (ℕ →₀ R) := fun k => Finsupp.lapply (c k)
  have h1 : ∀ j k, f j (v k) = 0 := fun j k => by simp [f, hvc]
  have hf1 : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0 :=
    eventually_all.2 fun k => (eventually_ne_atTop (c k)).mono fun n hn => by
      simp [f, Ne.symm hn]
  have h2 : ∀ j k, ψ j ((fun k => -Finsupp.single (c k) (1 : R)) k) = 0 := fun j k => by simp [w363611]
  let E₁ := w839806 v f h1 hf1
  let E₂ := w839806 (fun k => -Finsupp.single (c k) (1 : R)) ψ h2 hfin
  have hmul : ∀ x, (E₂ * E₁).1 x = E₂.1 (E₁.1 x) := fun x => rfl
  refine ⟨E₂ * E₁, fun x => ?_, ?_, fun k => ?_⟩
  · rw [hmul, w315949 _ _ _ _ (fun k => by simp [hc0 k]),
      w315949 _ _ _ _ w961853]
  · rw [hmul, w025404, w025404]
    simp [f, w774950, hc0]
  · rw [hmul, w025404, w025404]
    simp [f, Finsupp.single_apply, hc.eq_iff, w363611, hd]

theorem w518439 {Γ : Type} [Fintype Γ] {E : w131897 → Γ} (h : w369767 E) (c : Γ) : ∃ ω,
    E ω = c := by
  by_contra w713276
  push Not at w713276
  have hs : {ω | E ω = c} = ∅ := Set.eq_empty_of_forall_notMem fun ω => w713276 ω
  have hpos : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨c⟩)
  have h2 := h.2 c
  simp only [w357961.w080701.v780494, hs, MeasureTheory.measureReal_empty] at h2
  exact one_div_ne_zero hpos.ne' h2.symm

theorem w262188 (A : Type) [Fintype A] (k : A) : 0 < w585325 A k ∧ w585325 A k ≤
    Fintype.card A := by
  have := (Fintype.equivFin A k).isLt
  change 0 < (Fintype.equivFin A k : ℕ) + 1 ∧ (Fintype.equivFin A k : ℕ) + 1 ≤ Fintype.card A
  omega

theorem w945610 {p m : ℕ} (x : w617383 p m) : x ∈ w357961.w560388.hyp (1 : w234091 p m) 0 ↔ x 0 = 0 := by
  have : w357961.w560388.hyp (1 : w234091 p m) 0 = Finsupp.supported _ _ ({0}ᶜ : Set ℕ) := by
    rw [Finsupp.supported_eq_span_single]
    rfl
  rw [this, Finsupp.mem_supported]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_compl_iff,
      Set.mem_singleton_iff]
  exact ⟨fun h => by_contra fun h0 => h 0 h0 rfl, fun h0 l hl w308160 => hl (w308160 ▸ h0)⟩

end w056589

theorem w492899 : w056589 := by
  intro p _ m A A' _ _ _ _ Z L _ w189426
  classical
  have hy : ∀ j : A, ∃ y : A' → ZMod (p ^ (m + 1)),
      ∀ k, ∑ β, (L k β : ZMod (p ^ (m + 1))) * y β = if k = j then 1 else 0 := fun j => by
    obtain ⟨ω, hω⟩ := w056589.w518439 w189426 (fun k => if k = j then 1 else 0)
    exact ⟨fun β => Z β ω, fun k => congrFun hω k⟩
  choose y hy using hy
  let c : A → ℕ := fun k => w585325 A k + (Fintype.card A + Fintype.card A')
  have hc : Function.Injective c := fun a b h => (w585325 A).injective (by simpa [c] using h)
  have hA := w056589.w262188 A
  have hA' := w056589.w262188 A'
  have w970366 : ∀ j k, w585325 A j ≠ c k := fun j k => by
    obtain ⟨-, h⟩ := hA j; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  have w179122 : ∀ β k, w585325 A' β ≠ c k := fun β k => by
    obtain ⟨-, h⟩ := hA' β; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  obtain ⟨S, hS0, w634621, hS⟩ := w056589.w945056 (R := ZMod (p ^ (m + 1)))
    (fun k => Finsupp.single (w585325 A k) 1) (fun j => Finsupp.lapply (w585325 A j)) c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => by simp [(hA k).1.ne'])
    (fun j => by simp [(hA j).1.ne]) (fun j k => by simp [w970366 j k])
        (fun j k => by simp [Ne.symm (w970366 j k)])
    (fun j k => by simp [Finsupp.single_apply, (w585325 A).injective.eq_iff, eq_comm])
    ((eventually_gt_atTop (Fintype.card A)).mono fun n hn k => by
      obtain ⟨-, h⟩ := hA k; simp [Finsupp.single_apply]; omega)
  let v : A → (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun k => ∑ β, (L k β : ZMod (p ^ (m + 1))) • Finsupp.single (w585325 A' β) 1
  let ψ : A → Module.Dual (ZMod (p ^ (m + 1))) (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun j => ∑ β, y j β • Finsupp.lapply (w585325 A' β)
  have w573381 : ∀ k l, (∀ β, w585325 A' β ≠ l) → v k l = 0 := fun k l hl => by
    simp [v, hl]
  have hψ : ∀ j x, ψ j x = ∑ β, y j β * x (w585325 A' β) := fun j x => by simp [ψ]
  have w865778 : ∀ k β, v k (w585325 A' β) = L k β := fun k β => by
    simp [v, Finsupp.single_apply, (w585325 A').injective.eq_iff]
  have w317664 : ∀ β, w585325 A' β ≠ 0 := fun β => (hA' β).1.ne'
  obtain ⟨T, w404670, w706548, hT⟩ := w056589.w945056 v ψ c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => w573381 k 0 w317664)
    (fun j => by simp [hψ, w317664])
    (fun j k => w573381 j _ fun β => w179122 β k)
    (fun j k => by simp [hψ, fun β => Ne.symm (w179122 β k)])
    (fun j k => by
      rw [hψ]
      simp only [w865778, mul_comm (y j _)]
      rw [hy j k]
      by_cases h : j = k
      · subst h; simp
      · simp [h, Ne.symm h])
    ((eventually_gt_atTop (Fintype.card A')).mono fun n hn k => by
      have : ∀ β, n ≠ w585325 A' β := fun β => by obtain ⟨-, h⟩ := hA' β; omega
      simp [hψ, this])
  have w691372 : ∀ k, S.1.symm (Finsupp.single (w585325 A k) 1) = Finsupp.single (c k) 1 := fun k =>
    (LinearEquiv.symm_apply_eq _).2 (hS k).symm
  have w943294 : ∀ x, S.1.symm x 0 = x 0 := fun x => by
    conv_rhs => rw [← LinearEquiv.apply_symm_apply S.1 x]
    exact (hS0 _).symm
  have hg : ∀ x, (T * S⁻¹).1 x = T.1 (S.1.symm x) := fun x => rfl
  have hg0 : ∀ x, (T * S⁻¹).1 x 0 = x 0 := fun x => by rw [hg, w404670, w943294]
  refine ⟨T * S⁻¹, ?_, ?_, fun k => ?_⟩
  · refine (hg _).trans ?_
    rw [(LinearEquiv.symm_apply_eq _).2 w634621.symm, w706548]
  · ext x
    simp only [w357961.w560388.v481252, Submodule.mem_map, w056589.w945610]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hg0 z).trans hz
    · intro hx
      refine ⟨(T * S⁻¹).1.symm x, ?_, LinearEquiv.apply_symm_apply (T * S⁻¹).1 x⟩
      rw [← hg0, LinearEquiv.apply_symm_apply]
      exact hx
  · refine (hg _).trans ?_
    rw [w691372, hT]

end w439130.w906888.w565755

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w357961.w080701

namespace w380269

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {γ : ℝ → ℝ≥0} {n : ℕ}

theorem w703333 {E E' : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.w083519 n E) x) (hx' : Cone (S.w083519 n E) x') (hy : Cone (S.w083519 n E') y)
    (hy' : Cone (S.w083519 n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := w250976.1 hE
  have sub := (S.w152097 h₁).2
  have sub' := (S.w152097 h₂).2
  exact (w986775 ind (sub _ hx).1 (sub _ hx').1 (sub _ (hx.box hx')).1 (sub _ hx).2 (sub _ hx').2
    (sub' _ hy).2 (sub' _ hy').2).2.2.symm

theorem w806064 (hγ : w727035 p γ) {κ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : w695525.w681938 κ (S.v532100 γ n a) (S.v532100 γ n b))
    (s' : w695525.w681938 κ (S.v532100 γ n a') (S.v532100 γ n b')) :
    w695525.w681938 κ (S.v532100 γ n (a + a')) (S.v532100 γ n (b + b')) := fun E E' hE => by
  have w745764 := w695525.w089268 hE κ
  obtain ⟨h₁, h₂, -⟩ := w250976.1 hE
  have h₃ := (w250976.1 w745764).1
  have m := fun {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) => S.w138903 hγ hE
  rw [S.w952652 hγ h₃, S.w952652 hγ h₁, S.w952652 hγ h₂,
      w703333 S w745764 (m h₃ _) (m h₃ _) (m h₂ _) (m h₂ _),
    w703333 S hE (m h₁ _) (m h₁ _) (m h₂ _) (m h₂ _), s E E' hE, s' E E' hE]

theorem w073764 (hγ : w727035 p γ) (i : ℕ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0}
    (hab : ∀ k, w499190 a (k + i) ≤ w499190 b k) :
    w695525.w681938 ((p : ZMod (p ^ n)) ^ i * χ) (S.v532100 γ n a) (S.v532100 γ n b) := by
  have single : ∀ (j : Fin n) t E, w369767 E →
      S.v532100 γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E =
          t • S.G γ n (j + 1) E :=
    fun j t E hE => by rw [S.w091168 hγ hE j fun _ e => by simp [e], Pi.single_eq_same]
  refine w695525.w576666 (ι := Unit) i
    (P := fun A B => w695525.w681938 ((p : ZMod (p ^ n)) ^ i * χ) (S.v532100 γ n fun k => A ((), k))
      (S.v532100 γ n fun k => B ((), k)))
    (fun A B A' B' s s' => w806064 S hγ s s') (fun B E E' _ => ?_) (fun _ j t hj => ?_)
    (fun _ j j' t hj => ?_) (A := fun q => a q.2) (B := fun q => b q.2) fun _ k => hab k
  · exact congrArg (· ⊞₂ _) ((S.w039570 γ _).trans (S.w039570 γ _).symm)
  · have gen := (S.w826114 hγ j.2 (Nat.zero_le n) (by omega : (j : ℕ) + 1 ≤ 0 + i) χ).smul t
    refine gen.congr (single j t) fun E hE => ?_
    rw [S.w006941 hγ hE]
    exact (S.w039570 γ E).trans (w903466.v171606 t).symm
  · exact ((S.w826114 hγ j.2 j'.2 (by omega) χ).smul t).congr (single j t) (single j' t)

theorem w453756 (hγ : w727035 p γ) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → w131897 → ZMod (p ^ n)}
    (hE : w369767 fun ω α => E α ω) {α β : σ} (e : α ≠ β) (a : σ × Fin n → ℝ≥0) :
    S.v248192 γ n E a = (S.v532100 γ n (fun j => a (α, j)) (E α) ⊞₂ S.v532100 γ n (fun j => a (β, j))
        (E β)) ⊞₂
      w381257 ((Finset.univ.erase α).erase β) fun δ => S.v532100 γ n (fun j => a (δ, j)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := S.w500293 hE
  flat.w540025 (u := fun δ => S.v532100 γ n (fun j => a (δ, j)) (E δ)) e fun δ =>
    mem δ _ (S.w138903 hγ ((w834876.1 hE).1 δ) _)

end w380269

theorem w714345 : w380269 := by
  intro p _ _ W _ D S U lam m hU hI _ σ _ _ E a α γ i χ e hE hl
  have hγ := w018765 (p := p) hU.measurableSet hI
  have w215508 : w369767 fun ω δ => Function.update E α
      (fun ω => E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) δ ω := by
    simpa using w695525.w571633 hE e 1 ((p : ZMod (p ^ (m + 1))) ^ i * χ)
  rw [w380269.w453756 S hγ w215508 e, w380269.w453756 S hγ hE e, Function.update_self,
    Function.update_of_ne e.symm, w380269.w073764 S hγ i χ hl _ _ (w695525.w644385 hE e)]
  refine congrArg _ (w660159 fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

end w439130.w906888.w565755

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w439130.w906888 w357961 w357961.w075803 w903466 w357961.w560388

namespace w529491

variable {p : ℕ} [Fact p.Prime]

theorem w184056 {A : Type} [Fintype A] (r : A → v608917 p) (l : ℕ) :
    w102906 r l = ∑ k, if w585325 A k = l then r k else 0 := by
  unfold w102906
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.single_apply]

theorem w088090 {A : Type} [Fintype A] (r : A → v608917 p) : w102906 r 0 = 0 := by
  rw [w184056]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : w585325 A k ≠ 0 := by simp [w585325]
  simp [this]

theorem w735014 {A : Type} [Fintype A] (r : A → v608917 p) (k : A) : w102906 r (w585325 A k) =
    r k := by
  rw [w184056, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [(w585325 A).injective.ne hb]
  · simp

theorem w533038 {A : Type} [Fintype A] (n : ℕ) (r r' : A → v608917 p)
    (h : ∀ k, (p : v608917 p) ^ n ∣ r k - r' k) : (w102906 r).v341837 n (w102906 r') := by
  intro l
  rw [w184056, w184056, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  split_ifs
  · exact h k
  · simp

theorem w823212 {A σ : Type} [Fintype A] {w : Matrix σ A (v608917 p)} (hw : w012146 w)
    (α : σ) :
    (w102906 (w α)).v522967 := by
  have w713276 : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ := Function.ne_iff.mp w713276
  exact ⟨w585325 A l, by rw [w735014]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end w529491

open w529491 in
theorem w529553 : w529491 := by
  intro p _ _ _ _ _ S U lam m _ _ _ R A σ _ _ _ Z w w' a _ hw hc
  have w706694 : ∀ α (j : Fin (m + 1)), R.Λ.line (w102906 (w α)) ((j : ℕ) + 1) =
      R.Λ.line (w102906 (w' α)) ((j : ℕ) + 1) := fun α j =>
    R.Λ.congr _ _ _ (w088090 _) (w088090 _) (w823212 hw α) (by omega)
      (w533038 _ _ _ (hc α))
  unfold w575309
  simp only [w706694]

end w439130.w906888.w565755

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w439130.w906888 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w091798

variable {p : ℕ} [Fact p.Prime]

theorem w514767 {Γ : Type} (a b : w354531) (Z : w131897 → Γ) : w205776 (a * b) Z = w205776 a (w205776 b Z) :=
  rfl

theorem w745889 {m : ℕ} (v : w844553 p) : w988010 (1 : w234091 p m) v = v := by
  have one : (((1 : ZMod (p ^ (m + 1))).val : ℕ) : v608917 p) = 1 := by
    have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
    rw [ZMod.val_one, Nat.cast_one]
  unfold w988010
  conv_rhs => rw [← Finsupp.sum_single v]
  refine Finsupp.sum_congr fun l _ => ?_
  ext k
  simp [w018176, v663444, Finsupp.single_apply, -ZMod.natCast_val, one]

theorem w088090 {A : Type} [Fintype A] (r : A → v608917 p) : w102906 r 0 = 0 := by
  simp [w102906, Finsupp.finsetSum_apply, w585325]

theorem w735014 {A : Type} [Fintype A] (r : A → v608917 p) (k : A) : w102906 r (w585325 A k) =
    r k := by
  simp only [w102906, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right ((w585325 A).injective.ne hb)) (by simp),
      ite_eq_left rfl]

theorem w235187 {A : Type} [Fintype A] (r : A → v608917 p) (l : ℕ)
    (h : w102906 r l ≠ 0) :
    ∃ k, w585325 A k = l := by
  by_contra hl
  push Not at hl
  apply h
  simp [w102906, Finsupp.finsetSum_apply, hl]

theorem w823212 {A σ : Type} [Fintype A] {w : Matrix σ A (v608917 p)} (hw : w012146 w)
    (α : σ) :
    (w102906 (w α)).v522967 := by
  have w713276 : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ : ∃ l, (w α l).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact w713276 (funext h)
  exact ⟨w585325 A l, by rw [w735014]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end w091798

open w091798 in
theorem w856879 : w091798 := by
  intro hC hM p _ _ W _ D S U lam m hU hUI w112801 R A σ _ _ _ Z w a g w512847 hw
  have hZ' : w369767 (fun ω α => w205776 g (fun ω α => Z α ω) ω α) := w512847.w205776 g
  have line : ∀ α (j : Fin (m + 1)), (g * v735729 m Z) • w169362 R.hφ
      (R.Λ.line (w102906 (w α)) ((j : ℕ) + 1)) =
      v735729 m (fun α => w205776 g (Z α)) • w169362 R.hφ (R.Λ.line (w102906 (w α)) ((j : ℕ) + 1)) := by
    intro α j
    have key := hM p W D S U lam m hU hUI w112801 R (v735729 m fun α => w205776 g (Z α)) (g * v735729 m Z) 1
        (w102906 (w α))
      ((j : ℕ) + 1) (w088090 _) (w823212 hw α) (by omega) rfl (w129485 _) (by
        intro l hl
        obtain ⟨k, rfl⟩ := w235187 _ l hl
        rw [w514767, hC p m Z w512847 k]
        exact (hC p m (fun α => w205776 g (Z α)) hZ' k).symm)
    rwa [w745889] at key
  unfold w575309
  rw [smul_smul, w080701.w093033, w080701.w093033]
  congr 1
  funext α
  rw [w080701.w093033, w080701.w093033]
  congr 1
  funext j
  rw [smul_comm (g * v735729 m Z), smul_comm (v735729 m _), line α j]

end w439130.w906888.w565755

end

end
