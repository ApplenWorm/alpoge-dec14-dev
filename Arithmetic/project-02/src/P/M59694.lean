module

public import P.M63296

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w346257
open w903466 v767560 w080701 w080701.w352282
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {η l η' l' : ℝ} {D : v873289 W} {G : w583508 W j}
variable {w225239 w471001 : ℝ → ℝ≥0} {S : Set ℝ}

theorem w241588 (hb : w265261 p η' l' w225239 w471001) (h' : w080701.w478944 p η' l') (hA : w247121 η' l' ⊆ S) (i : ℕ) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    w662315 η l j (v395425 p l') (S.indicator w225239) i μ - v384309 η' l' = w662315 η l j (w452652 η' l') (v034202 η' l') i μ ∧
      w662315 η l j (v395425 p l') (S.indicator w471001) i μ - v384309 η' l' = w662315 η l j (w452652 η' l') 0 i μ := by
  obtain ⟨v₁, v₂⟩ := hb.val μ hμ
  have plus : S.indicator w225239 μ - v384309 η' l' = v034202 η' l' μ := by
    by_cases hS : μ ∈ S
    · rwa [Set.indicator_of_mem hS]
    · have z : v034202 η' l' μ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 fun e => hS (hA ((h'.v596775 μ).2.1 e)))
      simp [hS, z]
  have minus : S.indicator w471001 μ - v384309 η' l' = 0 := by
    by_cases hS : μ ∈ S <;> simp [hS, tsub_eq_zero_of_le v₁]
  rw [w673578 h']
  by_cases hw : μ ∈ w247121 η l
  · rcases lt_trichotomy i j with lt | rfl | gt
    · simp [w662315, w609296, ite_apply, hw, lt, lt.ne]
    · simp [w662315, w609296, ite_apply, hw, plus, minus]
    · simp [w662315, w609296, ite_apply, hw, gt.ne', gt.not_gt]
  · by_cases i₀ : i = 0 <;> simp [w662315, w609296, ite_apply, hw, i₀, plus, minus]

variable [W.IsDense]
variable (D) in
theorem w593049 (hb : w265261 p η' l' w225239 w471001) (h : w080701.w478944 p η l) (hS : MeasurableSet S) (c : ℝ≥0)
    {X Y : w131897 → ZMod (p ^ (j + 1))} (hE : w369767 (v908891 X Y)) :
    c • w685730 D η l j X Y ⊞₂ w551518 D η l j (S.indicator fun _ => l'.toNNReal) (w070878 p) X Y (6 : ZMod p) =
      v201174 D η l j c (S.indicator w225239) (v132842 1 6 X Y) ⊞₂ v201174 D η l j c (S.indicator w471001) (v132842 1 2 X Y) := by
  have hw : MeasurableSet (w247121 η l) := measurableSet_Ioo
  have w871664 := w500738 one_ne_zero 6 hE
  have e : v132842 (-4) 1 Y (v132842 1 6 X Y) = v132842 1 2 X Y := funext fun ω => by
    simp only [v132842, Equiv.apply_symm_apply]
    congr 1
    module
  have w318793 := w500738 (neg_ne_zero.2 (w976379 h)) 1 (w160262 w871664)
  rw [e] at w318793
  have w918499 := w160262 w318793
  obtain ⟨u, u', -⟩ := w250976.1 w918499
  let ω : ℕ → ℝ → ℝ≥0 := fun i => if i < j then w609296 η l else 0
  have hω : ∀ i, w485894 p (ω i) := fun i => by
    dsimp only [ω]
    split_ifs
    exacts [w856684 η l, w485894.const 0]
  have one : ∀ {m : ℕ} {a : ℝ → ℝ≥0}, w485894 p a → ∀ i, w485894 p (if i = m then a else 0) := fun ha i => by
    split_ifs
    exacts [ha, w485894.const 0]
  have w740982 : ∀ a : ℝ → ℝ≥0, w662315 η l j c a = c • ω +
      ((fun i => if i = 0 then a * (1 - w609296 η l) else 0) + fun i => if i = j then a * w609296 η l else 0) := fun a => by
    funext i
    rw [w662315, add_assoc]
    simp [ω]
  have V : w685730 D η l j X Y = w901719 D (j + 1) ω (v132842 1 6 X Y) ⊞₂ w901719 D (j + 1) ω (v132842 1 2 X Y) := by
    rw [w685730, w744239, w540388 j.le_succ (fun _ => w856684 η l) (w250976.1 hE).1,
      w540388 j.le_succ (fun _ => w856684 η l) (w250976.1 hE).2.1,
      ← w561969 D hω hω (fun _ _ _ => le_rfl) hE one_ne_zero 6, w661912, w661912 (w901719 D _ ω (v132842 1 6 X Y)),
      ← e, w561969 D hω hω (fun _ _ _ => le_rfl) (w160262 w871664) (neg_ne_zero.2 (w976379 h)) 1]
  have p₁ := hb.hp.v371112 (hS.diff hw)
  have p₂ := hb.hm.v371112 (hS.diff hw)
  have p₃ := hb.hp.v371112 (hS.inter hw)
  have p₄ := hb.hm.v371112 (hS.inter hw)
  have hc : ∀ i, w485894 p ((c • ω) i) := fun i => (hω i).smul c
  have add : ∀ {γ δ : ℕ → ℝ → ℝ≥0}, (∀ i, w485894 p (γ i)) → (∀ i, w485894 p (δ i)) → ∀ i, w485894 p ((γ + δ) i) :=
    fun hγ hδ i => (hγ i).add (hδ i)
  rw [v201174, v201174, w740982, w740982]
  simp only [w977680]
  rw [(w543219 D hc hc (add (one p₁) (one p₃)) (add (one p₂) (one p₄)) w918499).1,
    (w543219 D (one p₁) (one p₂) (one p₃) (one p₄) w918499).1,
    (w625531 hω hω c u).2.1, (w625531 hω hω c u').2.1, ← w658576, ← V,
    w245494 D j.succ_pos _ u, w245494 D j.succ_pos _ u', w245494 D j.lt_succ_self _ u,
    w245494 D j.lt_succ_self _ u', w551518, (w977680 _ _).1, (w977680 _ _).2,
    hb.w173384 D (hS.diff hw) (w143573 hE j.succ_pos), hb.w173384 D (hS.inter hw) (w143573 hE j.lt_succ_self),
    w531014 _ _ _ _ j.succ_pos, w531014 _ _ _ _ j.succ_pos, w531014 _ _ _ _ j.lt_succ_self, w531014 _ _ _ _ j.lt_succ_self]
  rfl

variable {O : w787681 D η l G} (h : w080701.w478944 p η l) (hG : w767388 D η l j G)
include h hG
theorem w482450 (hb : w265261 p η' l' w225239 w471001) (hS : MeasurableSet S) {x : w583508 W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) {g : w234091 p j} (hg : Base g) :
    w569116 O (v395425 p l') (S.indicator w225239) (S.indicator w471001) (v812354 p (w070878 p)
      (w501155 x (fun E => l'.toNNReal • G.up (j + 1) E) (w864189 (v099498 g 0)) (w864189 (v099498 g 1))) (6 : ZMod p)) := by
  have hE := w988908 g zero_ne_one
  have ny := w238697 (O.w823148 h hG).w228972 l'.toNNReal
  have fix : ∀ v : OnePoint (ZMod p), v050344 (v908891 (w864189 (v099498 g 0)) (w864189 (v099498 g 1)))
      (w501155 x (fun E => l'.toNNReal • G.up (j + 1) E) (w864189 (v099498 g 0)) (w864189 (v099498 g 1)) v) := fun v =>
    (w297391 hx.w228972.eqv ny.eqv (w418397 hE v).1).mono (w418397 hE v).2.1
  refine ⟨((w296129 _).fib _ _ _ fun v _ => fix v).mono hg.w966344, w703280 h hG hg.sp ?_, ?_, ?_, ?_⟩
  · have := w160238.v892529 h hG (w070878 p) (fun v _ => (hx.w246715 h hG g v).1) (6 : ZMod p)
    convert this using 1
    rw [w886486 zero_ne_one, v395425, Finset.sum_const, smul_add, Finsupp.smul_single, Finsupp.smul_single]
    simp
  · rw [hx.w687943 h hG, hb.w482450 _ _ _ _ (w618105 g zero_ne_one) S hS, hg.w371281, hg.w848412,
      w684039 O h hG g zero_ne_one, w019895 h hG g 1 _ _ hg.sp, ← w684039 O h hG 1 zero_ne_one]
    rfl
  · have n₁ := (hx.w617778 h hG hE (w070878 p) (w296191 h).ge (w243658 h)).1
    have n₂ := w259899 D (by linarith [h.w868376]) hE (w282015 h)
      (w935758 (η := η) (l := l) (j := j) (ϱ := v395425 p l') (hb.hp.v371112 hS))
      (w935758 (η := η) (l := l) (j := j) (ϱ := v395425 p l') (hb.hm.v371112 hS))
    have e := (w266199 (W := W) (w037973 hE) _ (w282015 h)).1
    rw [w075987, w075987, w540025, w540025, hg.w325211, hg.w317746] at e
    rw [w593049 D hb h hS _ hE, w075987, w540025] at n₁
    rw [hg.w325211, hg.w317746] at n₂
    simp only [w252377, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, w174063, w654768] at n₂
    rw [w106172, e]
    exact w503970 n₁ (w773520 n₂)
  · obtain ⟨-, w871664, iA⟩ := w250976.1 (w000708 (p := p) (j := j))
    have i := iA.mono hg.w966344 fun _ _ e => e
    have u₃ := w250976.2 ⟨hE, w871664, i⟩
    obtain ⟨w275999, -, iX⟩ := w250976.1 (u₃.comp (w546029 (Equiv.prodAssoc _ _ _)) :
      w369767 (v908891 (w864189 (v099498 g 0)) (v908891 (w864189 (v099498 g 1)) (w694725 p j 2))))
    obtain ⟨τ, t₁, t₂⟩ := w707265 w275999 iX fun z => Equiv.addRight z.2
    have tX : ∀ ω, w864189 (v099498 g 0) (τ.1.symm ω) = w864189 (v099498 g 0) ω + w694725 p j 2 ω := congrFun t₁
    have w393421 : ∀ ω, w864189 (v099498 g 1) (τ.1.symm ω) = w864189 (v099498 g 1) ω := fun ω => congrArg Prod.fst (congrFun t₂ ω)
    have w563421 : w205776 τ (w694725 p j 2) = w694725 p j 2 := funext fun ω => congrArg Prod.snd (congrFun t₂ ω)
    refine ⟨τ, ?_, ?_, w563421, ?_⟩
    · rw [hg.w113641]; funext ω; simp only [Function.comp_apply, tX, w393421]; ring
    · rw [hg.w901984]; funext ω; simp only [Function.comp_apply, tX, w393421]; ring
    rw [w661912, v395425, ← w786064 w871664 i.symm _ _ fun v _ => fix v]
    refine (w747817 {τ}).fib _ _ _ (fun v w573381 _ e => ?_) τ rfl
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 w573381
    obtain ⟨w977210, fL, -⟩ := w418397 hE (s : OnePoint (ZMod p))
    obtain ⟨w036002, w308694, -⟩ := w250976.1 w977210
    have w951282 : w205776 τ (w339665 (w864189 (v099498 g 0)) (w864189 (v099498 g 1)) (s : OnePoint (ZMod p))) =
        fun ω => w339665 (w864189 (v099498 g 0)) (w864189 (v099498 g 1)) (s : OnePoint (ZMod p)) ω + w694725 p j 2 ω := by
      funext ω; simp only [w339665, Function.comp_apply, tX, w393421]; ring
    rw [e, Function.Embedding.coeFn_mk, w501155, w497732, w497732, hx.w228972.eqv τ _ w036002, ny.eqv τ _ w308694, smul_comm, w700113 τ w871664.1,
      w563421, w951282, show w205776 τ (w734374 (w864189 (v099498 g 0)) (w864189 (v099498 g 1)) (s : OnePoint (ZMod p))) = _ from funext w393421,
      w661912 (x _), w661912 (x _)]
    exact w185264 hx.w228972.eqv hx.le (w250976.2 ⟨w977210, w871664, i.mono fL fun _ _ e => e⟩) (ny.w252960 _ w308694)
      (ny.eqv.v062926 w308694)

end w357961.w560388.w346257
