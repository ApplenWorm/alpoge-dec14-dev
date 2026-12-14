module

public import P.M49789

namespace w357961.w534253.w357961.w080701.w036615
export _root_.w357961.w080701.w036615 (w252960)
end w357961.w534253.w357961.w080701.w036615
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w887121 w904530 w660159 w975095)
end w357961.w534253.w357961.w080701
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

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {σ : Type} [Fintype σ] {n : ℕ}

abbrev w035907 (i : ℕ) (E : σ → w131897 → ZMod (p ^ n)) : w131897 → σ → ZMod (p ^ i) := fun ω α => v040221 p i (E α ω)

abbrev w432545 (i : ℕ) (E : σ → w131897 → ZMod (p ^ n)) : w131897 → {a : σ × Fin n // i ≤ a.2} → ZMod p :=
  fun ω a => w117678 p a.1.2 (E a.1.1 ω)

structure w228368 (D : v873289 W) (E : σ → w131897 → ZMod (p ^ n)) (𝒦 : Set W.M.F) : Prop where
  flat : w062227 𝒦
  w173384 : ∀ {γ}, w485894 p γ → ∀ α, ∀ i < n, D.w173384 γ (w117678 p i ∘ E α) ∈ 𝒦
  w252960 : ∀ x ∈ 𝒦, w521195 x
  fix : ∀ x ∈ 𝒦, v050344 (fun ω α => E α ω) x
  w780036 : ∀ {Δ : Type} (Z : w131897 → Δ) (P : σ → ℕ → Prop),
    (∀ ω ω', Z ω = Z ω' ↔ ∀ α, ∀ i < n, P α i → w117678 p i (E α ω) = w117678 p i (E α ω')) → w851296 W Z ∈ 𝒦

namespace w228368

variable {D : v873289 W} {E : σ → w131897 → ZMod (p ^ n)} {𝒦 : Set W.M.F} (h : w228368 D E 𝒦)

include h

omit [Fintype σ] in
theorem v040221 (α : σ) {i : ℕ} (hi : i ≤ n) : w851296 W (v040221 p i ∘ E α) ∈ 𝒦 := by
  refine h.w780036 _ (fun β k => β = α ∧ k < i) fun ω ω' => ?_
  rw [Function.comp_apply, Function.comp_apply, w459080 hi]
  exact ⟨fun hd => by rintro β k - ⟨rfl, hk⟩; exact hd k hk, fun hd k hk => hd α k (hk.trans_le hi) ⟨rfl, hk⟩⟩

omit [Fintype σ] in
theorem low {i : ℕ} (hi : i ≤ n) : w851296 W (w035907 i E) ∈ 𝒦 := by
  refine h.w780036 _ (fun _ k => k < i) fun ω ω' => ?_
  simp only [w035907, funext_iff, w459080 hi]
  exact ⟨fun hd β k _ hk => hd β k hk, fun hd β k hk => hd β k (hk.trans_le hi) hk⟩

omit [Fintype σ] in
theorem high (i : ℕ) : w851296 W (w432545 i E) ∈ 𝒦 := by
  refine h.w780036 _ (fun _ k => i ≤ k) fun ω ω' => ?_
  simp only [w432545, funext_iff, Subtype.forall, Prod.forall, Fin.forall_iff]

omit [Fintype σ] in
theorem w596062 (α : σ) : w532075 W n (E α) ∈ 𝒦 := by
  exact h.flat.w298875 fun i hi => h.v040221 α (Finset.mem_range.1 hi).le

theorem w267720 : w075987 W n E ∈ 𝒦 := by
  exact h.flat.w298875 fun α _ => h.w596062 α

omit [Fintype σ] in
theorem w901719 {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, w485894 p (γ i)) (α : σ) : w901719 D n γ (E α) ∈ 𝒦 := by
  exact h.flat.w298875 fun i hi => h.w173384 (hγ i) α i (Finset.mem_range.1 hi)

end w228368

variable [W.IsDense] [DecidableEq σ] {E L : σ → w131897 → ZMod (p ^ n)}

theorem w904035 (D : v873289 W) (hE : w369767 fun ω α => E α ω) : ∃ 𝒦, w228368 D E 𝒦 := by
  classical
  have hF := w775807 hE
  obtain ⟨𝒦, w947021, w789783, hfix, -⟩ := v873289.flat D hF
  refine ⟨𝒦, w947021, fun hγ α i hi => w789783 _ (α, ⟨i, hi⟩) hγ, fun x hx => (hfix x hx).1,
    fun x hx => (hfix x hx).2.mono fun ω ω' hw => funext fun q => congrArg (w117678 p q.2) (congrFun hw q.1),
    fun Z P w512847 => ?_⟩
  rw [w845605 hF (Finset.univ.filter fun q : σ × Fin n => P q.1 q.2) fun ω ω' => by
    rw [w512847]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall, Fin.forall_iff, Function.comp_apply]]
  refine w947021.w298875 fun q _ => ?_
  rw [← D.one (w117678 p q.2 ∘ E q.1) ((w834876.1 hF).1 q)]
  exact w789783 1 q w191077.w735187

omit [W.IsDense] in
theorem w385507 (hE : w369767 fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : w369767 (w035907 i E) := by
  let c := ZMod.castHom (pow_dvd_pow p hi) (ZMod (p ^ i))
  have hf : Function.Surjective (AddMonoidHom.compLeft c.toAddMonoidHom σ) := fun v =>
    ⟨fun α => (ZMod.ringHom_surjective c (v α)).choose,
      funext fun α => (ZMod.ringHom_surjective c (v α)).choose_spec⟩
  convert hE.comp (w904530 _ hf) using 1
  funext ω α
  exact w659106 hi (E α ω)

theorem w637279 (hE : w369767 fun ω α => E α ω) : w075987 W n E = w381257 (Finset.range n) fun i => w851296 W (w035907 i E) := by
  obtain ⟨D⟩ := w480219 (W := W)
  obtain ⟨𝒦, h⟩ := w904035 D hE
  unfold w075987 w532075
  rw [h.flat.w132189 (u := fun α i => w851296 W (v040221 p i ∘ E α)) fun α _ i hi => h.v040221 α (Finset.mem_range.1 hi).le]
  exact w660159 fun i hi => (w845605 (e := fun α => v040221 p i ∘ E α) (w385507 hE (Finset.mem_range.1 hi).le)
    Finset.univ fun ω ω' => by simp [funext_iff]).symm

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem w933111.w606721 (h : w933111 E L) {i : ℕ} (hi : i ≤ n) : w851296 W (w035907 i L) = w851296 W (w035907 i E) := by
  exact w715882 (fun ω ω' hw => funext ((h i hi ω ω').1 (congrFun hw)))
    fun ω ω' hw => funext ((h i hi ω ω').2 (congrFun hw))

theorem w933111.w267720 (h : w933111 E L) (hE : w369767 fun ω α => E α ω) : w075987 W n L = w075987 W n E := by
  rw [w637279 (h.w405995 hE), w637279 hE]
  exact w660159 fun i hi => h.w606721 (Finset.mem_range.1 hi).le

omit [W.IsDense] in
theorem w481628 (hE : w369767 fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : Indep (w035907 i E) (w432545 i E) := by
  exact w133732 (w775807 hE) (fun q : σ × Fin n => (q.2 : ℕ) < i)
    (fun ω ω' hd => funext fun α => (w459080 hi _ _).2 fun k hk => hd (α, ⟨k, hk.trans_le hi⟩) hk)
    fun ω ω' hd => funext fun a => hd a.1 (not_lt.2 a.2)

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem w094692 {i : ℕ} (hi : i ≤ n) : w851296 W (v908891 (w035907 i E) (w432545 i E)) = w851296 W fun ω α => E α ω := by
  refine w715882 (fun ω ω' hw => Prod.ext (funext fun α => congrArg (v040221 p i) (congrFun hw α))
    (funext fun a => congrArg (w117678 p a.1.2) (congrFun hw a.1.1))) fun ω ω' hw => funext fun α => ?_
  have h2 := (w459080 le_rfl (E α ω) (E α ω')).2 fun k hk => by
    by_cases hki : k < i
    · exact (w459080 hi _ _).1 (congrFun (congrArg Prod.fst hw) α) k hki
    · exact congrFun (congrArg Prod.snd hw) ⟨(α, ⟨k, hk⟩), not_lt.1 hki⟩
  rwa [w517652, w517652] at h2

private theorem w315271 (B : w036615) {q : W.M.F} (hq : w610132 q) : B.w932892 W q :=
  w964890.v187697 (I := ∅) (fun g _ _ _ => by rw [hq B.g⁻¹, hq g]) (Finset.disjoint_empty_right _)

omit [W.IsDense] in
private theorem w533949 {B : w036615} {y : W.M.F} (hy : B.w662836 y) (c : ℝ≥0) : B.w662836 (c • y) := by
  show w964890 B.I (B.g⁻¹ • c • y)
  rw [smul_comm]
  exact fun g I' hr hd => by rw [smul_comm, hy g I' hr hd]

omit [W.IsDense] in
private theorem w596320 (y : W.M.F) {τ : Type} (s : Finset τ) (u : τ → W.M.F) :
    ∑ j ∈ s, w530770 y (u j) ≤ w530770 y (w381257 s u) := by
  rw [w381257, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, List.sum_cons]; linarith [w828581 y (u a) (l.map u |>.foldr (· ⊞₂ ·) 0)]

theorem w315823 {B : w036615} {x w972207 : W.M.F} (hxc : w521195 w972207 ∧ B.w662836 w972207) (hx : B.w662836 x) {ϱ : ℝ≥0}
    (h : x ⊞₂ w972207 = ϱ • B.top W) : w560912.w880964 x (w972207 ⊞₂ ϱ • B.v480196 W) ∧ w521195 (w972207 ⊞₂ ϱ • B.v480196 W) ∧
      B.w662836 (w972207 ⊞₂ ϱ • B.v480196 W) ∧
      ∀ u, B.w662836 u → ϱ * w530770 u (B.top W) ≤ w530770 u x + w530770 u w972207 → w560912.w746031 x (w972207 ⊞₂ ϱ • B.v480196 W) u := by
  have w254376 : w521195 x := fun q hq => by
    have h1 := w828581 q x w972207
    rw [h, w659468, w044525 q x, w044525 q w972207, w887121 hxc.1 hxc.2 (w315271 B hq), w044525 q] at h1
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ϱ.coe_nonneg ((w036615.w252960 B).1 q hq)]
  rcases eq_or_ne ϱ 0 with rfl | w041845
  · rw [w903466.v720974] at h
    rw [w903466.v720974, w360789]
    refine ⟨h, hxc.1, hxc.2, fun u _ hu => (w560912.w880964.w083920 h).2 ?_⟩
    have h1 := w828581 u x w972207
    rw [h, w087532] at h1
    show w530770 u x + w530770 u w972207 = 0
    simp only [NNReal.coe_zero, zero_mul] at hu
    linarith
  have w266882 : ∀ y : W.M.F, ϱ • ϱ⁻¹ • y = y := fun y => by rw [smul_smul, mul_inv_cancel₀ w041845, one_smul]
  have h1 : ϱ⁻¹ • x ⊞₂ ϱ⁻¹ • w972207 = B.top W := by rw [← w658576, h, smul_smul, inv_mul_cancel₀ w041845, one_smul]
  obtain ⟨w339905, hN, hon, hk⟩ := v387518 ⟨w254376.smul _, w533949 hx _⟩ ⟨hxc.1.smul _, w533949 hxc.2 _⟩ h1
  have w167635 : ϱ • (ϱ⁻¹ • w972207 ⊞₂ B.v480196 W) = w972207 ⊞₂ ϱ • B.v480196 W := by rw [w658576, w266882]
  refine ⟨by simpa only [w266882, w167635] using w339905.smul ϱ, w167635 ▸ hN.smul ϱ, w167635 ▸ w533949 hon ϱ, fun u hu hle => ?_⟩
  have hk := (hk u hu).2 (by
    rw [w659468, w659468, ← mul_add]
    calc w530770 u (B.top W) = ((ϱ⁻¹ : ℝ≥0) : ℝ) * (ϱ * w530770 u (B.top W)) := by
          rw [← mul_assoc, ← NNReal.coe_mul, inv_mul_cancel₀ w041845, NNReal.coe_one, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (ϱ⁻¹).coe_nonneg)
  simpa only [w266882, w167635] using w339905.w305559 hk ϱ

theorem w697326 (hE : w369767 fun ω α => E α ω) {B : w036615} (hB : B.Is fun ω α => E α ω) :
    ∃ w264715, w560912.w880964 (w075987 W n E) w264715 ∧ (w521195 (w075987 W n E) ∧ B.w662836 (w075987 W n E)) ∧
      (w521195 w264715 ∧ B.w662836 w264715) ∧ (∀ y, B.w932892 W y → w560912.w746031 (w075987 W n E) w264715 y) ∧
      ∀ i < n, ∀ y, v050344 (fun ω α => w117678 p i (E α ω)) y → w560912.w746031 (w075987 W n E) w264715 y := by
  obtain ⟨D⟩ := w480219 (W := W)
  obtain ⟨𝒦, h⟩ := w904035 D hE
  have hon : ∀ x ∈ 𝒦, w521195 x ∧ B.w662836 x := fun x hx => ⟨h.w252960 x hx, (h.fix x hx).on hB.ge⟩
  have hm : ∀ i ∈ Finset.range n, w851296 W (w035907 i E) ∈ 𝒦 := fun i hi => h.low (Finset.mem_range.1 hi).le
  have hm' : ∀ i ∈ Finset.range n, w851296 W (w432545 i E) ∈ 𝒦 := fun i _ => h.high i
  have hmm : ∀ i ∈ Finset.range n, w851296 W (w035907 i E) ⊞₂ w851296 W (w432545 i E) ∈ 𝒦 :=
    fun i hi => h.flat.box _ (hm i hi) _ (hm' i hi)
  have hT : ∀ i ≤ n, B.top W = w851296 W (v908891 (w035907 i E) (w432545 i E)) := fun i hi => by rw [hB.top, w094692 hi]
  have hsum : w075987 W n E ⊞₂ w381257 (Finset.range n) (fun i => w851296 W (w432545 i E)) = (n : ℝ≥0) • B.top W := by
    rw [w637279 hE, show (n : ℝ≥0) = ((Finset.range n).card : ℝ≥0) by simp, ← w975095,
      w660159 fun i hi => (hT i (Finset.mem_range.1 hi).le).trans (w878789 (w481628 hE (Finset.mem_range.1 hi).le)).1]
    refine h.flat.ext (h.flat.box _ (h.flat.w298875 hm) _ (h.flat.w298875 hm')) (h.flat.w298875 hmm) fun z hz => ?_
    rw [h.flat.add _ (h.flat.w298875 hm) _ (h.flat.w298875 hm') _ hz, h.flat.w667358 hz hm, h.flat.w667358 hz hm',
      h.flat.w667358 hz hmm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => (h.flat.add _ (hm i hi) _ (hm' i hi) _ hz).symm
  have hx := hon _ h.w267720
  obtain ⟨w339905, hN, w408410, hk⟩ := w315823 (hon _ (h.flat.w298875 hm')) hx.2 hsum
  refine ⟨_, w339905, hx, ⟨hN, w408410⟩, fun y hy => (w339905.w584887 y).2 ?_, fun i hi y hy => ?_⟩
  · rw [w044525 y, w044525 y, w887121 hx.1 hx.2 hy, w887121 hN w408410 hy, add_zero]
  have w716559 : v050344 (fun ω α => E α ω) y := hy.mono fun ω ω' hw => funext fun α => congrArg (w117678 p i) (congrFun hw α)
  refine hk y (w716559.on hB.ge) ?_
  have key : ∀ j ∈ Finset.range n, w530770 y (B.top W) = w530770 y (w851296 W (w035907 j E)) + w530770 y (w851296 W (w432545 j E)) := by
    intro j hj
    have hjn := (Finset.mem_range.1 hj).le
    rcases lt_or_ge i j with hij | hji
    · have hl : v050344 (w035907 j E) y := hy.mono fun ω ω' hw => funext fun α =>
        (w459080 hjn _ _).1 (congrFun hw α) i hij
      obtain ⟨e1, e2⟩ := w075432 (w481628 hE hjn) hl
      rw [hT j hjn, e1, e2, add_zero]
    · have hh : v050344 (w432545 j E) y := hy.mono fun ω ω' hw => funext fun α => congrFun hw ⟨(α, ⟨i, hi⟩), hji⟩
      obtain ⟨e1, e2⟩ := w075432 (w481628 hE hjn).symm hh
      rw [hT j hjn, w715882 (Z' := v908891 (w432545 j E) (w035907 j E)) (fun ω ω' hw => Prod.ext (congrArg Prod.snd hw)
        (congrArg Prod.fst hw)) (fun ω ω' hw => Prod.ext (congrArg Prod.snd hw) (congrArg Prod.fst hw)), e1, e2, zero_add]
  have hs := Finset.sum_congr rfl key
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  rw [w637279 hE, NNReal.coe_natCast, hs]
  linarith [w596320 y (Finset.range n) fun j => w851296 W (w035907 j E), w596320 y (Finset.range n) fun j => w851296 W (w432545 j E)]

end w357961.w534253.w357961.w080701
