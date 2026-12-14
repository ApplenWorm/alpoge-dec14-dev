module

public import P.M38209
public import P.M88238

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w660918
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section w138881
variable {Z X' Y' : V → Type} [∀ v, Fintype (Z v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

theorem w201461 (h : w280625 S T) : w280625 T S := ⟨h.2, h.1⟩

theorem w601326 {U : (∀ v, Z v) → ℚ} (h : w280625 S T) (h' : w280625 T U) : w280625 S U :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem w109259 {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : w280625 S T) (h' : w280625 S' T') :
    w280625 (w595371 S S') (w595371 T T') := ⟨h.1.w595371 h'.1, h.2.w595371 h'.2⟩

theorem w019745 (h : w280625 S T) (hT : T ≠ 0) : S ≠ 0 := h.2.v163401.v915263 hT

theorem w604870 (e : ∀ v, X v ≃ Y v) (h : ∀ x, S x = T fun v => e v (x v)) {G : Flat} {y : V → v297605} {c : ℝ}
    (hT : w449557 G T y c) : w449557 G S y c :=
  (w449557.v973109 (fun v => e v) (fun v => (e v).injective) (fun x => (h x).symm)
    fun x _ v => (e v).surjective (x v)).1 hT

end w138881

def w067307 (Wo : V → Type) [∀ v, Fintype (Wo v)] : ℝ := ∑ v, Real.log (Fintype.card (Wo v))

def v986516 (T : (∀ v, X v) → ℚ) (y : V → v297605) (ord : V → ℕ) (h j : ℝ) (𝒢 : Set Flat) : Prop :=
  ∃ (w914793 Wo : V → Type) (_ : ∀ v, Fintype (w914793 v)) (_ : ∀ v, Fintype (Wo v)) (O : (∀ v, w914793 v × Wo v) → ℚ),
    w280625 O T ∧ w417749 O ord h ∧ ∀ G ∈ 𝒢, w449557 G O y (w067307 Wo - j)

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → v297605} {ord : V → ℕ} {h h' j j' : ℝ} {𝒢 : Set Flat}

theorem v986516.congr (hS : v986516 S y ord h j 𝒢) (e : w280625 S T) : v986516 T y ord h j 𝒢 :=
  let ⟨w914793, Wo, i₁, i₂, O, hO, hc⟩ := hS
  ⟨w914793, Wo, i₁, i₂, O, w601326 hO e, hc⟩

omit [DecidableEq V] in
private theorem w811875 {Wo w167489 : V → Type} [∀ v, Fintype (Wo v)] [∀ v, Fintype (w167489 v)]
    (w : ∀ v, Wo v) (w' : ∀ v, w167489 v) : w067307 (fun v => Wo v × w167489 v) = w067307 Wo + w067307 w167489 := by
  rw [w067307, w067307, w067307, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul]
  · exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w v⟩).ne'
  · exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w' v⟩).ne'

theorem v986516.w595371 (hS : v986516 S y ord h j 𝒢) (hT : v986516 T y ord h' j' 𝒢) (hS0 : S ≠ 0) (w404670 : T ≠ 0) :
    v986516 (w595371 S T) y ord (h + h') (j + j') 𝒢 := by
  obtain ⟨w914793, Wo, _, _, O, hO, hc, w125360⟩ := hS
  obtain ⟨w147319, w167489, _, _, O', w494166, hc', w266023⟩ := hT
  have h0 := w019745 hO hS0
  have w918091 := w019745 w494166 w404670
  obtain ⟨x, -⟩ := Function.ne_iff.1 h0
  obtain ⟨x', -⟩ := Function.ne_iff.1 w918091
  have he : ∀ z, w545288 O O' z = w357961.w595371 O O' fun v => Equiv.prodProdProdComm _ _ _ _ (z v) := fun _ => rfl
  refine ⟨_, _, inferInstance, inferInstance, w545288 O O', w601326 (w280625.v230986 _ he) (w109259 hO w494166),
    hc.w545288 hc', fun G hG => w604870 _ he ?_⟩
  rw [w811875 (fun v => (x v).2) fun v => (x' v).2, add_sub_add_comm]
  exact (w125360 G hG).w595371 h0 w918091 (w266023 G hG)

def v632250 (p : Prop) [Decidable p] (M : Type) : (¬p → M) × (p → M) ≃ M where
  toFun x := if h : p then x.2 h else x.1 h
  invFun a := (fun _ => a, fun _ => a)
  left_inv x := by
    by_cases h : p
    · exact Prod.ext (funext fun h' => absurd h h') (funext fun _ => dite_eq_left h)
    · exact Prod.ext (funext fun _ => dite_eq_right h) (funext fun h' => absurd h' h)
  right_inv a := by simp

theorem w841014 {p : Prop} [Decidable p] {M : Type} (h : ¬p) (x : (¬p → M) × (p → M)) :
    v632250 p M x = x.1 h := dite_eq_right h

instance w636720 (p : Prop) (M : Type) [Fintype M] : Fintype (p → M) := Fintype.ofFinite _

theorem w746171 {p : Prop} (h : p) (M : Type) [Fintype M] : Fintype.card (p → M) = Fintype.card M :=
  Fintype.card_congr ⟨fun f => f h, fun a _ => a, fun _ => rfl, fun _ => rfl⟩

theorem w203294 {p : Prop} (h : ¬p) (M : Type) : Subsingleton (p → M) :=
  ⟨fun _ _ => funext fun h' => absurd h' h⟩

theorem w352616 {p : Prop} (h : ¬p) (M : Type) [Fintype M] : Fintype.card (p → M) = 1 :=
  have := w203294 h M
  Fintype.card_eq_one_iff.2 ⟨fun h' => absurd h' h, fun _ => Subsingleton.elim ..⟩

omit [DecidableEq V] in
theorem w443351 (out : V → Prop) [DecidablePred out] :
    w067307 (fun v => out v → X v) = ∑ v with out v, Real.log (Fintype.card (X v)) := by
  rw [w067307, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with w573381
  · rw [w746171 w573381]
  · simp [w352616 w573381]

section unit
variable {M : Type} [Fintype M] [DecidableEq M]

private theorem w307250 {U : Finset V} {s : V} (hs : s ∈ U) (w472461 : ∀ v ∈ U, v ≠ s → ord s < ord v) :
    w417749 (fun x : ∀ v, (¬(v = s ∨ v ∉ U) → M) × ((v = s ∨ v ∉ U) → M) => w472680 U fun v => v632250 _ M (x v))
      ord 0 := by
  refine ⟨fun v x => if v = s ∨ v ∉ U then 1 else if v632250 _ M (x v) = v632250 _ M (x s) then 1 else 0,
    fun v x => by positivity, fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · by_cases w573381 : v = s ∨ v ∉ U
    · simp only [w573381, ite_true]
    · obtain ⟨hvs, hvU⟩ := not_or.1 w573381
      simp only [w841014 w573381, h1, h2 s (w472461 v (not_not.1 hvU) hvs)]
  · by_cases w573381 : v = s ∨ v ∉ U
    · simp only [ite_eq_left w573381, sum_const, card_univ, nsmul_eq_mul, mul_one]
      rw [w352616 (not_not.2 w573381), Nat.cast_one]
    · simp only [ite_eq_right w573381, Function.update_self, Function.update_of_ne (Ne.symm (not_or.1 w573381).1),
        w841014 w573381, sum_boole, Nat.cast_le_one, card_le_one, mem_filter, mem_univ, true_and]
      exact fun a ha b hb => funext fun _ => ha.trans hb.symm
  · simp only [Real.exp_zero, one_mul, w472680]
    split_ifs with hx
    · rw [Rat.cast_one, abs_one]
      refine (prod_eq_one fun v _ => ?_).ge
      by_cases w573381 : v = s ∨ v ∉ U
      · exact ite_eq_left w573381
      · rw [ite_eq_right w573381, ite_eq_left (hx v (not_not.1 (not_or.1 w573381).2) s hs)]
    · rw [Rat.cast_zero, abs_zero]
      positivity

theorem w706384 [Nonempty V] [Nonempty M] (w472461 : Function.Injective ord) (U : Finset V) :
    v986516 (w472680 (A := M) U) y ord 0 0 𝒢 := by
  wlog hU : U.Nonempty
  · obtain ⟨t⟩ := ‹Nonempty V›
    have he : w472680 (A := M) U = w472680 {t} := funext fun z => by simp [w472680, not_nonempty_iff_eq_empty.1 hU]
    exact he ▸ this w472461 {t} (singleton_nonempty t)
  obtain ⟨s, hs, w159613⟩ := exists_min_image U ord hU
  refine ⟨_, _, inferInstance, inferInstance, _, w280625.v230986 (fun v => v632250 _ M) fun _ => rfl,
    w307250 hs fun v w573381 hvs => (w159613 v w573381).lt_of_ne fun h => hvs (w472461 h).symm,
    fun G _ => w604870 (fun v => v632250 _ M) (fun _ => rfl) ?_⟩
  have hout : (univ.filter fun v => v = s ∨ v ∉ U) = insert s Uᶜ := by ext; simp
  rw [sub_zero, w443351 (X := fun _ => M), hout, sum_const, card_insert_of_notMem (by simpa), nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, add_comm]
  exact w261772 G hU y

end unit

private theorem w235217 [Nonempty V] (w472461 : Function.Injective ord) {m : ℕ} {X : Fin m → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} (h0 : ∀ i, T i ≠ 0)
    (hT : ∀ i, v986516 (T i) y ord 0 0 𝒢) : v986516 (w127807 T) y ord 0 0 𝒢 := by
  induction m with
  | zero =>
    refine (w706384 (M := Unit) w472461 ∅).congr (w280625.v230986 (fun v => Equiv.ofUnique _ _) fun _ => ?_)
    simp [w472680, w127807]
  | succ m ih =>
    have h := (hT 0).w595371 (ih (fun i => h0 i.succ) fun i => hT i.succ) (h0 0) (w388647 fun i => h0 i.succ)
    rw [add_zero] at h
    refine h.congr (w201461 (w280625.v230986 (fun v => (Fin.consEquiv fun i => X i v).symm) fun _ => ?_))
    exact Fin.prod_univ_succ _

theorem w638363 [Nonempty V] (w472461 : Function.Injective ord) (z : v955943 V) : v986516 z.w401430 y ord 0 0 𝒢 :=
  w235217 w472461 (fun _ => w842208 _) fun _ => w706384 w472461 _

theorem w026385 (t : V) : ∃ ord : V → ℕ, Function.Injective ord ∧ ∀ v ≠ t, ord t < ord v := by
  refine ⟨fun v => if v = t then 0 else Fintype.equivFin V v + 1, fun u v h => ?_, fun v w573381 => by simp [w573381]⟩
  by_cases hu : u = t <;> by_cases w573381 : v = t <;> simp_all [Fin.ext_iff.symm]

theorem w146242 (w472461 : Function.Injective ord) {t : V} (ht : ∀ v ≠ t, ord t < ord v) (A : Finset (X t))
    (hA : ∀ x, S x ≠ 0 → x t ∈ A) (w125360 : ∀ G ∈ 𝒢, w449557 G S y (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(S x : ℝ)| ≤ Real.exp h) : v986516 S y ord h j 𝒢 := by
  classical
  let B : ∀ v, Finset (X v) := Function.update (fun _ => univ) t A
  let e : ∀ v, (¬v = t → B v) × (v = t → B v) → X v := fun v a => (v632250 (v = t) (B v) a).1
  have he : ∀ v, Function.Injective (e v) := fun v => Subtype.val_injective.comp (v632250 _ _).injective
  have hrange : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v) := fun x hx v => by
    have hB : x v ∈ B v := by
      by_cases w573381 : v = t
      · subst w573381
        simpa [B] using hA x hx
      · simp [B, w573381]
    exact ⟨(v632250 _ _).symm ⟨x v, hB⟩, by simp [e]⟩
  have _ := w203294 (not_not.2 (rfl : t = t)) (B t)
  refine ⟨_, _, inferInstance, inferInstance, fun z => S fun v => e v (z v),
    ⟨w356815.sub' e fun _ => rfl, w356815.v973109 e he (fun _ => rfl) hrange⟩,
    w191995 w472461 t ht (fun v w573381 => w203294 w573381 _) fun a => le_trans ?_ (hh (e t a)),
    fun G hG => (w449557.v973109 e he (fun _ => rfl) hrange).1 ?_⟩
  · have hinj : Function.Injective fun (z : ∀ v, (¬v = t → B v) × (v = t → B v)) v => e v (z v) :=
      fun z z' h => funext fun v => he v (congrFun h v)
    rw [← sum_image (f := fun x => |(S x : ℝ)|) hinj.injOn]
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => abs_nonneg _
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    rw [hz]
  · rw [w443351 (X := fun v => B v), filter_eq', ite_eq_left (mem_univ t), sum_singleton, Fintype.card_coe]
    simpa only [B, Function.update_self] using w125360 G hG

end w357961.v174784.w660918
