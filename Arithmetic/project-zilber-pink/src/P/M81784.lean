module

public import P.M78842
public import P.M47331

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.v687446
open w903466 w904492
variable {K : Type} [Field K] {M : w322504.{0} K} {I J : Type} [Fintype I] [Fintype J]

theorem w510621 {S : M.Sub Unit} {u : Module.End K M.W} :
    S.v240138 u ↔ ∀ w ∈ v602622 S, u w ∈ v602622 S :=
  ⟨fun h w hw => h _ hw, fun h x hx => h (x ()) hx⟩
theorem w166061 {ι : Type} [Fintype ι] {S : M.Sub ι} {u : M.tov747052.w775052} :
    S.v240138 u.1 ↔ S.v945542 u ≤ S := by
  refine ⟨fun h y hy => ?_, fun h x hx => h (v747052.Sub.w046610.2 ⟨x, hx, rfl⟩)⟩
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.w046610.1 hy
  exact h x hx
theorem v960394 {P N : M.Sub Unit} {q : Module.End K M.W} (hP : ∀ w, w ∈ v602622 P ↔ q w = w)
    (hq : ∀ w, q w ∈ v602622 P) (h : IsCompl P N) (hN : N.v240138 q) (w : M.W) :
    w ∈ v602622 N ↔ q w = 0 := by
  have hN' := w510621.1 hN
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have := w362631.2 ⟨hq w, hN' w hw⟩
    rw [h.inf_eq_bot] at this
    exact w680132.1 this
  · obtain ⟨a, ha, b, hb, rfl⟩ := w039789.1 (h.sup_eq_top ▸ w425913 w)
    rw [map_add, (hP a).1 ha] at hw
    rw [eq_neg_of_add_eq_zero_left hw]
    exact (v602622 N).add_mem ((v602622 N).neg_mem (hN' b hb)) hb
theorem w263567 {P N : M.Sub Unit} {q u : M.tov747052.w775052} (hq : q * q = q)
    (hP : ∀ w, w ∈ v602622 P ↔ q.1 w = w) (hN : ∀ w, w ∈ v602622 N ↔ q.1 w = 0) (h : P.v240138 u.1)
    (h' : N.v240138 u.1) :
    Commute u q := by
  have qq : ∀ w, q.1 (q.1 w) = q.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val hq) w
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  have h1 : q.1 (u.1 (q.1 w)) = u.1 (q.1 w) := (hP _).1 (w510621.1 h _ ((hP _).2 (qq w)))
  have h2 : q.1 (u.1 (w - q.1 w)) = 0 :=
    (hN _).1 (w510621.1 h' _ ((hN _).2 (by rw [map_sub, qq, sub_self])))
  rw [map_sub, map_sub, h1, sub_eq_zero] at h2
  exact h2.symm
private theorem w696817 {S : M.Sub Unit} {f g : Module.End K M.W} (hf : S.v240138 f)
    (hg : S.v240138 g) : S.v240138 (f * g) := fun x hx => hf _ (hg x hx)
private theorem w374037 {S : M.Sub Unit} {f g : Module.End K M.W} (hf : S.v240138 f)
    (hg : S.v240138 g) : S.v240138 (f - g) := fun x hx => S.1.sub_mem (hf x hx) (hg x hx)
private theorem w478601.w484941 (F : w478601 M I) (k : I) : F.P {k} = F.pr k := by
  classical
  exact (Finset.sum_eq_single k (fun l _ hl => if_neg hl)
    (fun h => absurd (Finset.mem_univ k) h)).trans (if_pos (Set.mem_singleton k))
private theorem w478601.w249469 (F : w478601 M I) (A : Set I) (w : M.W) :
    w ∈ v602622 (F.E Aᶜ) ↔ F.p A w = 0 :=
  ⟨fun hw => w478601.w400189 hw fun k hk hk' => hk hk', fun h0 =>
    w478601.w158438 (A := Set.univ) (F.w396903 ▸ w425913 w) h0 fun k _ hk => hk⟩
private theorem w622518 {u : M.tov747052.w775052} (hu : u * u = u) {S : M.Sub Unit}
    (h : ∀ w, w ∈ v602622 S ↔ u.1 w = w) : v747052.Sub.v945542 u ⊤ = S :=
  le_antisymm (w876561 fun w hw => (h w).2 ((w800774 hu).1 hw))
    (w876561 fun w hw => (w800774 hu).2 ((h w).1 hw))
private theorem w133766 (c : w904492.v174840 M) : ∃ F : w478601 M (Finset.Icc (-c.R : ℤ) c.R),
    (∀ m : ℤ, c.z.step m = F.E {k | m ≤ (k : ℤ)}) ∧
    (∀ m : ℤ, c.z'.step (-m) = F.E {k | (k : ℤ) ≤ m}) ∧ (∀ k, F.E {k} = w189907 c k) ∧
    ∀ S : M.Sub Unit, w560912.w911999 c.z c.z' S → ∀ k, S.v240138 (F.pr k).1 := by
  obtain ⟨π, idem, w775305, sum, w373349, hz, hz', w990904⟩ := c.v420153
  have zero : ∀ m ∉ Finset.Icc (-c.R : ℤ) c.R, π m = 0 := fun m hm => by
    rw [← mul_one (π m), ← sum, Finset.mul_sum]
    exact Finset.sum_eq_zero fun i hi => w775305 m i fun e => hm (e ▸ hi)
  let F : w478601 M (Finset.Icc (-c.R : ℤ) c.R) :=
    ⟨fun k => π k, fun k => idem k, fun k l h => w775305 k l fun e => h (Subtype.ext e),
      (Finset.sum_coe_sort (Finset.Icc _ _) π).trans sum⟩
  have one : ∀ k, F.E {k} = v747052.Sub.v945542 (π k) ⊤ := fun k =>
    congrArg (v747052.Sub.v945542 · ⊤) (w478601.w484941 F k)
  have sup : ∀ r : ℤ → Prop, ⨆ i, ⨆ (_ : r i), v747052.Sub.v945542 (π i) ⊤ = F.E {k | r k} := by
    refine fun r => le_antisymm (iSup₂_le fun i hi => ?_) (F.w435526 fun k hk => ?_)
    · by_cases hm : i ∈ Finset.Icc (-c.R : ℤ) c.R
      · rw [← one ⟨i, hm⟩]
        exact w478601.w689939 fun k hk => by rw [Set.mem_singleton_iff.1 hk]; exact hi
      · rw [zero i hm]
        refine v747052.Sub.w432579.2 fun x hx => ?_
        obtain ⟨y, -, rfl⟩ := v747052.Sub.w046610.1 hx
        exact (F.E _).1.zero_mem
    · rw [one k]
      exact le_iSup₂_of_le (k : ℤ) hk le_rfl
  exact ⟨F, fun m => (hz m).trans (sup fun i => m ≤ i), fun m => (hz' m).trans (sup fun i => i ≤ m),
    fun k => (one k).trans (w373349 k), fun S hS k => w166061.2 ((w990904 S).1 hS k)⟩
theorem w347271 (c : w904492.v174840 M) (n : ℤ) :
    IsCompl (c.z.step (n + 1 : ℤ)) (c.z'.step (-n : ℤ)) := by
  obtain ⟨F, hz, hz', -, -⟩ := w133766 c
  rw [hz, Int.cast_neg, hz']
  have : {k : Finset.Icc (-c.R : ℤ) c.R | (k : ℤ) ≤ n} =
      {k : Finset.Icc (-c.R : ℤ) c.R | n + 1 ≤ (k : ℤ)}ᶜ := by
    ext k
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
    omega
  rw [this]
  exact F.w483480 _
namespace w478601
private theorem w191091 (F : w478601 M I) {B : Set I} {S : M.Sub Unit} (h : IsCompl (F.E B) S)
    (hS : ∀ A, S.v240138 (F.p A)) : S = F.E Bᶜ := by
  refine le_antisymm (w876561 fun w hw => (w249469 F B w).2 ?_) (w876561 fun w hw => ?_)
  · have := w362631.2 ⟨F.w786214 B w, w510621.1 (hS B) w hw⟩
    rw [h.inf_eq_bot] at this
    exact w680132.1 this
  · obtain ⟨b, hb, s, hs, rfl⟩ := w039789.1 (h.sup_eq_top ▸ w425913 w)
    rw [← F.w191126.1 hw, map_add, w400189 (B := Bᶜ) hb fun k hk hk' => hk' hk, zero_add]
    exact w510621.1 (hS _) s hs
theorem w738220 (F : w478601 M I) {c : w904492.v174840 M} {f : I → ℤ}
    (hz : ∀ n : ℤ, c.z.step n = F.E {k | n ≤ f k})
    (hz' : ∀ a A, (c.z'.step a).v240138 (F.p A)) : F.v208099 c f := by
  intro a
  refine ⟨by rw [c.int.1 a, hz]; congr 1; ext k; simp only [Set.mem_setOf_eq, Int.ceil_le], ?_⟩
  have hc := w347271 c (-⌈a⌉)
  rw [neg_neg, hz] at hc
  rw [c.w318804.1 a, w191091 F hc (hz' _)]
  congr 1
  ext k
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le, ← Int.cast_neg, ← Int.ceil_le]
  omega
theorem w948418 (F : w478601 M I) {S : M.Sub Unit} {m : I → ℤ} (hS : F.w441683 m S)
    {A : ℤ → Set I} (h : ∀ k, S ⊓ F.E {l | m l = m k} = F.E (A (m k)) ⊓ F.E {l | m l = m k}) :
    S = F.E {k | k ∈ A (m k)} := by
  classical
  have e := fun w => F.w834174 m Set.univ w
  simp only [Set.univ_inter, w501560] at e
  refine le_antisymm (w876561 fun w hw => ?_) (w876561 fun w hw => ?_) <;> rw [← e w] <;>
    refine Submodule.sum_mem _ fun n hn => ?_ <;> obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hn
  · have h1 := w362631.2 ⟨hS (m k) w hw, F.w786214 _ w⟩
    rw [h k, ← w741550] at h1
    exact w319274 (w689939 fun l hl => by
      rw [Set.mem_setOf_eq, (show m l = m k from hl.2)]; exact hl.1) h1
  · have h1 := w202270 (B := {l | m l = m k}) (C := A (m k) ∩ {l | m l = m k}) hw
      fun l hl hl' => ⟨(show m l = m k from hl') ▸ hl, hl'⟩
    rw [w741550, ← h k] at h1
    exact (w362631.1 h1).1
theorem w477368 (F : w478601 M I) {S : M.Sub Unit} (h : ∀ k, S.v240138 (F.pr k).1) (A : Set I) :
    S.v240138 (F.p A) := by
  show S.v240138 (F.P A).1
  refine Finset.sum_induction _ (fun u : M.tov747052.w775052 => S.v240138 u.1)
    (fun u v hu w573381 x hx => S.1.add_mem (hu x hx) (w573381 x hx)) (fun x _ => S.1.zero_mem) fun k _ => ?_
  split_ifs
  exacts [h k, fun x _ => S.1.zero_mem]
theorem w040098 (F : w478601 M I) (k : I) : F.P {k} = F.pr k := w484941 F k
def v227210 (F : w478601 M I) (G : w478601 M J) (h : ∀ k l, Commute (F.pr k) (G.pr l)) :
    w478601 M (I × J) where
  pr q := F.pr q.1 * G.pr q.2
  idem q := by rw [(h q.1 q.2).symm.mul_mul_mul_comm, F.idem, G.idem]
  w775305 q q' hq := by
    rw [(h q'.1 q.2).symm.mul_mul_mul_comm]
    by_cases e : q.1 = q'.1
    · rw [G.w775305 _ _ fun e' => hq (Prod.ext e e'), mul_zero]
    · rw [F.w775305 _ _ e, zero_mul]
  sum := by rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, F.sum, G.sum, one_mul]
theorem w320238 (F : w478601 M I) (G : w478601 M J) (h) (A : Set I) :
    (F.v227210 G h).P {q | q.1 ∈ A} = F.P A := by
  classical
  simp only [w478601.P, w478601.v227210, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · exact (Finset.sum_congr rfl fun l _ => if_pos hk).trans
      (by rw [← Finset.mul_sum, G.sum, mul_one])
  · exact Finset.sum_eq_zero fun l _ => if_neg hk
theorem w185204 (F : w478601 M I) (G : w478601 M J) (h) (B : Set J) :
    (F.v227210 G h).P {q | q.2 ∈ B} = G.P B := by
  classical
  simp only [w478601.P, w478601.v227210, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with hl
  · exact (Finset.sum_congr rfl fun k _ => if_pos hl).trans
      (by rw [← Finset.sum_mul, F.sum, one_mul])
  · exact Finset.sum_eq_zero fun k _ => if_neg hl
private theorem w668644 (F : w478601 M I) (G : w478601 M J) (h) (A : Set I) :
    (F.v227210 G h).E {q | q.1 ∈ A} = F.E A :=
  congrArg (v747052.Sub.v945542 · ⊤) (F.w320238 G h A)
private theorem w806419 (F : w478601 M I) (G : w478601 M J) (h) (B : Set J) :
    (F.v227210 G h).E {q | q.2 ∈ B} = G.E B :=
  congrArg (v747052.Sub.v945542 · ⊤) (F.w185204 G h B)
def w296958 (Q : ℕ → M.tov747052.w775052) (n : ℕ) (h₀ : Q 0 = 1) (hn : Q n = 0)
    (mul : ∀ i j, Q i * Q j = Q (max i j)) :
    w478601 M (Fin n) where
  pr i := Q i - Q (i + 1)
  idem i := by simp [mul_sub, sub_mul, mul]
  w775305 i j h := by
    simp only [mul_sub, sub_mul, mul]
    rcases (Fin.val_ne_of_ne h).lt_or_gt with h | h
    · rw [max_eq_right h.le, max_eq_right h, max_eq_right (by omega), max_eq_right (by omega)]; simp
    · rw [max_eq_left h.le, max_eq_left (by omega), max_eq_left h, max_eq_left (by omega)]; simp
  sum := by
    rw [Fin.sum_univ_eq_sum_range (fun i => Q i - Q (i + 1)), Finset.sum_range_sub', h₀, hn,
      sub_zero]
theorem w878717 (Q : ℕ → M.tov747052.w775052) (n : ℕ) (h₀ hn mul) (k : Fin n) :
    (w296958 Q n h₀ hn mul).P {i | k ≤ i} = Q k := by
  calc (w296958 Q n h₀ hn mul).P {i | k ≤ i}
      = ∑ i : Fin n, (Q (max (k : ℕ) i) - Q (max (k : ℕ) (i + 1))) :=
        Finset.sum_congr rfl fun i _ => by
          split_ifs with hi
          · have hi' : (k : ℕ) ≤ i := hi
            rw [max_eq_right hi', max_eq_right (by omega)]
            rfl
          · have hi' : ¬(k : ℕ) ≤ i := hi
            rw [max_eq_left (by omega), max_eq_left (by omega), sub_self]
    _ = Q k := by
        rw [Fin.sum_univ_eq_sum_range (fun i => Q (max (k : ℕ) i) - Q (max (k : ℕ) (i + 1))),
          Finset.sum_range_sub', max_eq_left (Nat.zero_le _), max_eq_right k.2.le, hn, sub_zero]
end w478601

theorem w836453 (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : w560912.w880964 α α') (t : ℝ) :
    ∃ (q : M.tov747052.w775052) (y : M.F), q * q = q ∧ (∀ w, w ∈ v602622 (α.step t) ↔ q.1 w = w) ∧
      (∀ w, w ∈ v602622 (y.step 0) ↔ q.1 w = 0) ∧ w560912.w746031 α α' y ∧
      (∀ u u', w560912.w880964 u u' → w560912.w746031 u u' α → w560912.w746031 u u' α' → w560912.w746031 u u' y) ∧
      ∀ x, w560912.w746031 α α' x → ∀ b, (x.step b).v240138 q.1 := by
  obtain ⟨F, hz, hz', -, hS⟩ := w133766 (w231339 p h 0 (-t) 1)
  refine ⟨F.P {k | 0 ≤ (k : ℤ)}, (w231339 p h 0 (-t) 1).z'.v933416 (-1),
    by rw [F.w516006, Set.inter_self], fun w => ?_, fun w => ?_,
    fun a => (w720205 h 0 (-t) 1).2 _,
    fun u u' hu h₁ h₂ a => (w430623 h 0 (-t) 1 hu h₁ h₂).2 _,
    fun x hx b => w478601.w477368 F (hS _ (w476594 h 0 (-t) 1 hx b)) _⟩
  · rw [show α.step t = (w231339 p h 0 (-t) 1).z.step ((0 : ℤ) : ℝ) by rw [w685737]; norm_num [w381057,
      w560912.w664324, w560912.v050755, w560912.w955736], hz]
    exact F.w191126
  · rw [w560912.w328518, show (0 : ℝ) - -1 = -((-1 : ℤ) : ℝ) by norm_num, hz']
    refine (Iff.of_eq (congrArg (w ∈ v602622 ·) (congrArg F.E (Set.ext fun k => ?_)))).trans
      (w478601.w249469 F _ w)
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
    omega
structure w289150 (e : w904492.v174840 M) (α α' : M.F) (ϱ : ℕ) (Γ : Set ℝ) (I : Type) [Fintype I]
    extends w478601 M I where
  m : I → ℤ
  a : I → ℝ
  w206267 : ∀ k, |m k| ≤ e.R
  w222501 : ∀ k, a k ∈ Set.Icc (-ϱ : ℝ) ϱ
  w894191 : ∀ k, tow478601.E {l | m l = m k} = w189907 e (m k)
  w990904 : ∀ n S, w560912.w911999 e.z e.z' S → S.v945542 (tow478601.P {l | m l = n}) ≤ S
  le : ∀ s, tow478601.E {k | s ≤ a k} ≤ (α.v311397 ϱ).step s
  good : ∀ t ∈ Γ, tow478601.E {k | t ≤ a k} = (α.v311397 ϱ).step t
  w050415 : ∀ x : M.F, w560912.w746031 e.z e.z' x → w560912.w746031 α α' x → ∀ t A,
    (x.step t).v240138 (tow478601.p A)

theorem w477078 (e : w904492.v174840 M) : ∃ F : w478601 M (Finset.Icc (-e.R : ℤ) e.R),
    (∀ k, F.E {k} = w189907 e k) ∧ ∀ k S, w560912.w911999 e.z e.z' S → S.v240138 (F.pr k).1 := by
  obtain ⟨F, -, -, h, hS⟩ := w133766 e
  exact ⟨F, h, fun k S hk => hS S hk k⟩
theorem w758712 (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : w560912.w880964 α α') (ϱ : ℕ) :
    ∃ q : ℝ → M.tov747052.w775052, (∀ t, v747052.Sub.v945542 (q t) ⊤ = (α.v311397 ϱ).step t) ∧
      (∀ t ≤ (-ϱ : ℝ), q t = 1) ∧
      (∀ s t, q s * q t = q (max s t)) ∧
      (∀ x, w560912.w746031 α α' x → ∀ t b, (x.step b).v240138 (q t).1) ∧
      ∀ (e : w904492.v174840 M) (u : M.tov747052.w775052), w560912.w746031 e.z e.z' α → w560912.w746031 e.z e.z' α' →
        (∀ S, w560912.w911999 e.z e.z' S → S.v240138 u.1) → ∀ t, Commute u (q t) := by
  choose Q y w038899 hP hN hy w315725 hQx using fun t => w836453 p h t
  have w067924 : ∀ s t, Commute (Q s) (Q t) := fun s t =>
    w263567 (w038899 t) (hP t) (hN t) (hQx s α h.w472739 t) (hQx s _ (hy t) 0)
  have L : ∀ s t, s ≤ t → Q s * Q t = Q t := fun s t hst => Subtype.ext (LinearMap.ext fun w =>
    (hP s _).1 (w319274 (α.anti hst) ((hP t _).2
      (LinearMap.congr_fun (congrArg Subtype.val (w038899 t)) w))))
  refine ⟨fun t => if t ≤ -(ϱ : ℝ) then 1 else if t ≤ ϱ then Q t else 0, fun t => ?_,
    fun t ht => if_pos ht,
    fun s t => ?_, fun x hx t b => ?_, fun e u h₁ h₂ hu t => ?_⟩ <;> dsimp only
  · rw [w560912.w664324, NNReal.coe_natCast]
    split_ifs
    · exact w622518 (mul_one 1) fun w => ⟨fun _ => rfl, fun _ => w425913 w⟩
    · exact w622518 (w038899 t) (hP t)
    · refine w622518 (mul_zero 0) fun w => ?_
      rw [w680132]
      exact ⟨fun e => by subst e; exact map_zero _, fun e => e.symm⟩
  · rcases le_total s t with hst | hst
    · rw [max_eq_right hst]
      split_ifs <;> first | exact one_mul _ | exact mul_zero _ | exact L s t hst | skip
      all_goals (exfalso; linarith)
    · rw [max_eq_left hst]
      split_ifs <;> first | exact mul_one _ | exact zero_mul _ | skip
      all_goals first | exact (w067924 s t).eq.trans (L t s hst) | skip
      all_goals (exfalso; linarith)
  · split_ifs
    exacts [fun z hz => hz, hQx t x hx b, fun z _ => (x.step b).1.zero_mem]
  · split_ifs
    exacts [Commute.one_right u, w263567 (w038899 t) (hP t) (hN t) (hu _ (h₁ t))
      (hu _ (w315725 t e.z e.z' e.w224517 h₁ h₂ 0)), Commute.zero_right u]
theorem w438780 {q : ℝ → M.tov747052.w775052} {ϱ : ℝ} (w041845 : 0 ≤ ϱ) (one : ∀ t ≤ -ϱ, q t = 1)
    (mul : ∀ s t, q s * q t = q (max s t)) {Γ : Set ℝ} (hΓ : (Γ ∩ Set.Icc (-ϱ) ϱ).Finite) :
    ∃ (n : ℕ) (G : w478601 M (Fin n)) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (-ϱ) ϱ) ∧
      (∀ s ∈ Γ ∩ Set.Icc (-ϱ) ϱ, ∃ i, t i = s) ∧ (∀ i, G.P {j | t i ≤ t j} = q (t i)) ∧
      ∀ i, ∃ s s', G.pr i = q s - q s' ∨ G.pr i = q s := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℝ, T = insert (-ϱ) hΓ.toFinset := ⟨_, rfl⟩
  have mem : ∀ s, s ∈ T ↔ s = -ϱ ∨ s ∈ Γ ∩ Set.Icc (-ϱ) ϱ := by simp [hT]
  let f := T.orderEmbOfFin rfl
  obtain ⟨i₀, hi₀⟩ := (Finset.range_orderEmbOfFin T rfl).ge ((mem _).2 (.inl rfl))
  let Q : ℕ → M.tov747052.w775052 := fun k => if hk : k < T.card then q (f ⟨k, hk⟩) else 0
  have w178016 : ∀ i j, Q i * Q j = Q (max i j) := fun i j => by
    rcases le_total i j with hij | hij
    · rw [max_eq_right hij]
      by_cases hj : j < T.card
      · simp only [Q, dif_pos (lt_of_le_of_lt hij hj), dif_pos hj, mul,
          max_eq_right (f.monotone (Fin.mk_le_mk.2 hij))]
      · simp only [Q, dif_neg hj, mul_zero]
    · rw [max_eq_left hij]
      by_cases hi : i < T.card
      · simp only [Q, dif_pos (lt_of_le_of_lt hij hi), dif_pos hi, mul,
          max_eq_left (f.monotone (Fin.mk_le_mk.2 hij))]
      · simp only [Q, dif_neg hi, zero_mul]
  refine ⟨T.card, w478601.w296958 Q T.card ?_ (by simp [Q]) w178016, f, fun i => ?_,
    fun s hs => (Finset.range_orderEmbOfFin T rfl).ge ((mem s).2 (.inr hs)), fun i => ?_,
    fun i => ?_⟩
  · simp only [Q, dif_pos i₀.pos]
    exact one _ (by rw [← hi₀]; exact f.monotone (Nat.zero_le _))
  · rcases (mem _).1 (Finset.orderEmbOfFin_mem T rfl i) with h | h
    · rw [h]; exact ⟨le_rfl, by linarith⟩
    · exact h.2
  · rw [show {j | f i ≤ f j} = {j | i ≤ j} from Set.ext fun j => f.le_iff_le, w478601.w878717]
    simp [Q]
  · by_cases hi : (i : ℕ) + 1 < T.card
    exacts [⟨f i, f ⟨i + 1, hi⟩, .inl (by simp [Q, hi, w478601.w296958])⟩,
      ⟨f i, f i, .inr (by simp [Q, hi, w478601.w296958])⟩]
theorem w196662 (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : w560912.w880964 α α') (ϱ : ℕ) (e : w904492.v174840 M)
    (h₁ : w560912.w746031 e.z e.z' α) (h₂ : w560912.w746031 e.z e.z' α') {Γ : Set ℝ}
    (hΓ : (Γ ∩ Set.Icc (-ϱ : ℝ) ϱ).Finite) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (w289150 e α α' ϱ Γ I) := by
  obtain ⟨F, hF, w875129⟩ := w477078 e
  obtain ⟨q, hq, one, mul, w006465, comm⟩ := w758712 p h ϱ
  obtain ⟨N, G, t, w651524, w265075, w801325, w257384⟩ :=
    w438780 (ϱ := (ϱ : ℝ)) (Nat.cast_nonneg _) one mul hΓ
  have hc : ∀ k l, Commute (F.pr k) (G.pr l) := fun k l => by
    have hu := comm e _ h₁ h₂ (w875129 k)
    obtain ⟨s, s', hl | hl⟩ := w257384 l <;> rw [hl]
    exacts [(hu s).sub_right (hu s'), hu s]
  have hG : ∀ x, w560912.w746031 α α' x → ∀ s l, (x.step s).v240138 (G.pr l).1 := fun x hx s l => by
    obtain ⟨r, r', hl | hl⟩ := w257384 l <;> rw [hl]
    exacts [w374037 (w006465 x hx r s) (w006465 x hx r' s), w006465 x hx r s]
  have hle : ∀ s, (F.v227210 G hc).E {k | s ≤ t k.2} ≤ (α.v311397 ϱ).step s := fun s =>
    (w478601.w806419 F G hc {i | s ≤ t i}).trans_le (G.w435526 fun i hi =>
      ((w478601.w689939 (F := G) (B := {j | t i ≤ t j}) fun j hj => by
        rw [Set.mem_singleton_iff.1 hj]; exact le_refl (t i)).trans_eq
        ((congrArg (v747052.Sub.v945542 · ⊤) (w801325 i)).trans (hq _))).trans ((α.v311397 ϱ).anti hi))
  refine ⟨Finset.Icc (-e.R : ℤ) e.R × Fin N, inferInstance, ⟨{
    tow478601 := F.v227210 G hc
    m := fun k => k.1
    a := fun k => t k.2
    w206267 := fun k => abs_le.2 (Finset.mem_Icc.1 k.1.2)
    w222501 := fun k => w651524 k.2
    w894191 := fun k => (w478601.w668644 F G hc {x | (x : ℤ) = k.1}).trans
      ((congrArg F.E (Set.ext fun x => Subtype.ext_iff.symm)).trans (hF k.1))
    w990904 := fun n S hS =>
      (congrArg (S.v945542 · ≤ S) (w478601.w320238 F G hc {x | (x : ℤ) = n})).mpr
      (w166061.1 (w478601.w477368 F (w875129 · S hS) _))
    le := hle
    good := fun s hs => (hle s).antisymm (by
      show _ ≤ (F.v227210 G hc).E {q | q.2 ∈ {i | s ≤ t i}}
      rw [w478601.w806419, w560912.w664324, NNReal.coe_natCast]
      split_ifs with h₃ h₄
      · exact (G.w171562 (A := {i | s ≤ t i}) fun i => h₃.trans (w651524 i).1).ge
      · obtain ⟨i, rfl⟩ := w265075 s ⟨hs, (not_le.1 h₃).le, h₄⟩
        rw [w478601.E, w801325, hq, w560912.w664324, NNReal.coe_natCast, if_neg h₃, if_pos h₄]
      · exact bot_le)
    w050415 := fun x hx hx' s A =>
      w478601.w477368 _ (fun k => w696817 (w875129 k.1 _ (hx s)) (hG x hx' s k.2)) A }⟩⟩
end w357961.w080701.v687446
