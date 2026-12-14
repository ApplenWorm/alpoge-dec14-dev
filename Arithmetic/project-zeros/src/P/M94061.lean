module

public import P.M38209
public import P.M88238

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w660918
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

section w138881
variable {Z X' Y' : V → Type} [∀ v, Fintype (Z v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

theorem w201461 (h : w280625 S T) : w280625 T S :=
  ⟨h.2, h.1⟩

theorem w601326 {U : (∀ v, Z v) → ℚ} (h : w280625 S T) (h' : w280625 T U) : w280625 S U :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem w109259 {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : w280625 S T)
    (h' : w280625 S' T') :
    w280625 (w595371 S S') (w595371 T T') :=
  ⟨h.1.w595371 h'.1, h.2.w595371 h'.2⟩

theorem w019745 (h : w280625 S T) (hT : T ≠ 0) : S ≠ 0 :=
  h.2.v163401.v915263 hT

theorem w604870 (e : ∀ v, X v ≃ Y v) (h : ∀ x, S x = T fun v => e v (x v)) {G : Flat}
    {y : V → v297605} {c : ℝ}
    (hT : w449557 G T y c) : w449557 G S y c :=
  (w449557.v973109 (fun v => (e v).symm) (fun v => (e v).symm.injective) (by simp [h])
    fun x _ v => (e v).symm.surjective _).2 hT

end w138881

def w067307 (Wo : V → Type) [∀ v, Fintype (Wo v)] : ℝ := ∑ v, Real.log (Fintype.card (Wo v))

def v986516 (T : (∀ v, X v) → ℚ) (y : V → v297605) (ord : V → ℕ) (h j : ℝ) (𝒢 : Set Flat) : Prop :=
  ∃ (w914793 Wo : V → Type) (_ : ∀ v, Fintype (w914793 v)) (_ : ∀ v, Fintype (Wo v))
    (O : (∀ v, w914793 v × Wo v) → ℚ),
    w280625 O T ∧ w417749 O ord h ∧ ∀ G ∈ 𝒢, w449557 G O y (w067307 Wo - j)

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → v297605} {ord : V → ℕ} {h h' j j' : ℝ}
  {𝒢 : Set Flat}

theorem v986516.congr (hS : v986516 S y ord h j 𝒢) (e : w280625 S T) : v986516 T y ord h j 𝒢 := by
  obtain ⟨w914793, Wo, _, _, O, hO, ht⟩ := hS
  exact ⟨w914793, Wo, _, _, O, w601326 hO e, ht⟩

omit [DecidableEq V] in
private theorem w811875 {Wo w167489 : V → Type} [∀ v, Fintype (Wo v)] [∀ v, Fintype (w167489 v)]
    (w : ∀ v, Wo v) (w' : ∀ v, w167489 v) :
    w067307 (fun v => Wo v × w167489 v) = w067307 Wo + w067307 w167489 := by
  simp only [w067307, Fintype.card_prod, Nat.cast_mul, ← sum_add_distrib]
  exact sum_congr rfl fun v _ =>
    Real.log_mul (Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w v⟩).ne')
    (Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w' v⟩).ne')

theorem v986516.w595371 (hS : v986516 S y ord h j 𝒢) (hT : v986516 T y ord h' j' 𝒢) (hS0 : S ≠ 0)
    (w404670 : T ≠ 0) :
    v986516 (w595371 S T) y ord (h + h') (j + j') 𝒢 := by
  obtain ⟨w914793, Wo, _, _, O, hO, hc, ht⟩ := hS
  obtain ⟨w147319, w167489, _, _, O', w494166, hc', ht'⟩ := hT
  have h0 := w019745 hO hS0
  have w918091 := w019745 w494166 w404670
  obtain ⟨x, -⟩ := Function.ne_iff.1 h0
  obtain ⟨x', -⟩ := Function.ne_iff.1 w918091
  let e v := Equiv.prodProdProdComm (w914793 v) (w147319 v) (Wo v) (w167489 v)
  refine ⟨fun v => w914793 v × w147319 v, fun v => Wo v × w167489 v, inferInstance, inferInstance, w545288 O O',
    w601326 (w280625.v230986 e fun _ => rfl) (w109259 hO w494166),
    hc.w545288 hc', fun G hG => ?_⟩
  convert w604870 (S := w545288 O O') e (fun _ => rfl) ((ht G hG).w595371 h0 w918091 (ht' G hG)) using 1
  rw [w811875 (fun v => (x v).2) fun v => (x' v).2]
  ring

def v632250 (p : Prop) [Decidable p] (M : Type) : (¬p → M) × (p → M) ≃ M where
  toFun x := if h : p then x.2 h else x.1 h
  invFun a := (fun _ => a, fun _ => a)
  left_inv x := by
    by_cases h : p
    · exact Prod.ext (funext fun h' => absurd h h') (funext fun _ => dite_eq_left h)
    · exact Prod.ext (funext fun _ => dite_eq_right h) (funext fun h' => absurd h' h)
  right_inv a := by simp

theorem w841014 {p : Prop} [Decidable p] {M : Type} (h : ¬p) (x : (¬p → M) × (p → M)) :
    v632250 p M x = x.1 h :=
  dif_neg h

instance w636720 (p : Prop) (M : Type) [Fintype M] : Fintype (p → M) := Fintype.ofFinite _

theorem w203294 {p : Prop} (h : ¬p) (M : Type) : Subsingleton (p → M) :=
  ⟨fun _ _ => funext fun hp => (h hp).elim⟩

theorem w352616 {p : Prop} (h : ¬p) (M : Type) [Fintype M] : Fintype.card (p → M) = 1 :=
  Fintype.card_eq_one_iff.2 ⟨h.elim, fun _ => funext fun hp => (h hp).elim⟩

omit [DecidableEq V] in
theorem w443351 (out : V → Prop) [DecidablePred out] :
    w067307 (fun v => out v → X v) = ∑ v with out v, Real.log (Fintype.card (X v)) := by
  rw [w067307, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with w573381
  · haveI := uniqueProp w573381
    rw [Fintype.card_congr (Equiv.piUnique fun _ => X v)]
  · rw [w352616 w573381, Nat.cast_one, Real.log_one]

section unit
variable {M : Type} [Fintype M] [DecidableEq M]

private theorem w307250 {U : Finset V} {s : V} (hs : s ∈ U)
    (w472461 : ∀ v ∈ U, v ≠ s → ord s < ord v) :
    w417749 (fun x : ∀ v, (¬(v = s ∨ v ∉ U) → M) × ((v = s ∨ v ∉ U) → M) =>
      w472680 U fun v => v632250 _ M (x v))
      ord 0 := by
  refine ⟨fun v x =>
    if v = s ∨ v ∉ U then 1 else if v632250 _ M (x v) = v632250 _ M (x s) then 1 else 0,
    fun v x => by dsimp only; split_ifs <;> norm_num, fun v x x' h1 h2 => ?_, fun v x => ?_,
    fun x => ?_⟩
  · by_cases w573381 : v = s ∨ v ∉ U
    · simp [w573381]
    · simp only [if_neg w573381, w841014 w573381, h1, h2 s (w472461 v (by tauto) (by tauto))]
  · by_cases w573381 : v = s ∨ v ∉ U
    · simp only [w573381, if_true, sum_const, nsmul_eq_mul, mul_one, card_univ]
      exact Nat.cast_le_one.2
        (Fintype.card_le_one_iff_subsingleton.2 ⟨fun _ _ => funext fun h => absurd trivial h⟩)
    · simp only [w573381, if_false, Function.update_self,
        Function.update_of_ne (Ne.symm (not_or.1 w573381).1), w841014 w573381, sum_boole,
        Nat.cast_le_one]
      exact card_le_one.2 fun a ha b hb =>
        funext fun _ => (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm
  · dsimp only
    rw [Real.exp_zero, one_mul]
    unfold w472680
    split_ifs with w264725
    · rw [Rat.cast_one, abs_one]
      exact (prod_eq_one fun v _ => by
        split_ifs with w573381 h2 <;> first | rfl | exact absurd (w264725 v (by tauto) s hs) h2).ge
    · rw [Rat.cast_zero, abs_zero]
      exact prod_nonneg fun v _ => by split_ifs <;> norm_num

theorem w706384 [Nonempty V] [Nonempty M] (w472461 : Function.Injective ord) (U : Finset V) :
    v986516 (w472680 (A := M) U) y ord 0 0 𝒢 := by
  wlog hU : U.Nonempty generalizing U
  · convert this {Classical.arbitrary V} (by simp) using 1
    ext
    simp [not_nonempty_iff_eq_empty.1 hU, w472680]
  obtain ⟨s, hs, w159613⟩ := U.exists_min_image ord hU
  have hc : #({v | v = s ∨ v ∉ U} : Finset V) = 1 + #Uᶜ := by
    rw [show ({v | v = s ∨ v ∉ U} : Finset V) = insert s Uᶜ by ext; simp,
      card_insert_of_notMem (by simpa using hs), add_comm]
  refine ⟨fun v => ¬(v = s ∨ v ∉ U) → M, fun v => (v = s ∨ v ∉ U) → M, inferInstance,
    inferInstance, fun x => w472680 U fun v => v632250 _ M (x v),
    w280625.v230986 (fun v => v632250 _ M) fun _ => rfl,
    w307250 hs fun v w573381 hvs => (w159613 v w573381).lt_of_ne fun h => hvs (w472461 h).symm, fun G _ => ?_⟩
  convert w604870 (fun v => v632250 (v = s ∨ v ∉ U) M) (fun _ => rfl)
    (w261772 G hU y) using 1
  rw [w443351 (X := fun _ => M), sub_zero, sum_const, nsmul_eq_mul, hc, Nat.cast_add,
    Nat.cast_one]

end unit

private theorem w235217 [Nonempty V] (w472461 : Function.Injective ord) {m : ℕ}
    {X : Fin m → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} (h0 : ∀ i, T i ≠ 0)
    (hT : ∀ i, v986516 (T i) y ord 0 0 𝒢) : v986516 (w127807 T) y ord 0 0 𝒢 := by
  induction m with
  | zero =>
    refine v986516.congr (w706384 (M := Unit) w472461 ∅)
      (w280625.v230986 (fun v => Equiv.ofUnique _ _) fun _ => ?_)
    simp [w472680, w127807]
  | succ m ih =>
    have := (hT 0).w595371 (ih (fun i => h0 i.succ) fun i => hT i.succ) (h0 0)
      (w388647 fun i => h0 i.succ)
    simp only [add_zero] at this
    exact this.congr (w201461 (w280625.v230986 (fun v => (Fin.consEquiv fun i => X i v).symm)
      fun _ => Fin.prod_univ_succ _))

theorem w638363 [Nonempty V] (w472461 : Function.Injective ord) (z : v955943 V) :
    v986516 z.w401430 y ord 0 0 𝒢 :=
  w235217 w472461 (fun _ => w842208 _) fun _ => w706384 w472461 _

theorem w026385 (t : V) : ∃ ord : V → ℕ, Function.Injective ord ∧ ∀ v ≠ t, ord t < ord v := by
  refine ⟨fun v => if v = t then 0 else (Fintype.equivFin V v : ℕ) + 1, fun a b hab => ?_,
    fun v w573381 => by simp [w573381]⟩
  by_cases ha : a = t <;> by_cases hb : b = t <;> simp_all [Fin.val_inj]

theorem w146242 (w472461 : Function.Injective ord) {t : V} (ht : ∀ v ≠ t, ord t < ord v)
    (A : Finset (X t))
    (hA : ∀ x, S x ≠ 0 → x t ∈ A) (w125360 : ∀ G ∈ 𝒢, w449557 G S y (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(S x : ℝ)| ≤ Real.exp h) :
    v986516 S y ord h j 𝒢 := by
  let F : ∀ v, Finset (X v) := Function.update (fun v => univ) t A
  let e v (a : (¬v = t → F v) × (v = t → F v)) : X v := (v632250 (v = t) (F v) a).1
  have he v : Function.Injective (e v) := Subtype.val_injective.comp (v632250 _ _).injective
  have h0 x (hx : S x ≠ 0) v : x v ∈ Set.range (e v) := by
    have : x v ∈ F v := by rcases eq_or_ne v t with rfl | w573381 <;> simp [F, *]
    exact ⟨(v632250 _ _).symm ⟨x v, this⟩, by simp [e]⟩
  refine ⟨fun v => ¬v = t → F v, fun v => v = t → F v, inferInstance, inferInstance,
    fun z => S fun v => e v (z v), ⟨w356815.sub' e fun _ => rfl, w356815.v973109 e he (fun _ => rfl) h0⟩,
    ?_,
    fun G hG => ?_⟩
  · haveI := w203294 (not_not.2 (rfl : t = t)) (F t)
    refine w191995 w472461 t ht (fun v w573381 => w203294 w573381 _) fun a =>
      le_trans ?_ (hh (e t a))
    refine (sum_map _ ⟨fun x v => e v (x v), fun x x' hxx => funext fun v => he v (congr_fun hxx v)⟩
      fun x' => |(S x' : ℝ)|).ge.trans
      (sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_) fun _ _ _ => abs_nonneg _)
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hx'
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact congrArg (e t) hx
  · simpa [w443351 fun v => v = t, filter_eq', F]
      using (w449557.v973109 e he (fun _ => rfl) h0).1 (w125360 G hG)

end w357961.v174784.w660918
