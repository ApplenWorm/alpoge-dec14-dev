module

public import P.M94061
public import P.M31534

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w660918
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

section w602506
variable {P : Type}

def w602506 (F : v412880 P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  F.val (w156992 T y) - v510590 F ℓ G T y

variable {F : v412880 P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G) (w736210 : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
include hℓ hG w736210

theorem w475955 (h : w280625 S T) (hT : T ≠ 0) : w602506 F ℓ G S y = w602506 F ℓ G T y := by
  have hS := w019745 h hT
  rw [w602506, w602506, le_antisymm (F.mono _ _ y h.1.v163401 hS) (F.mono _ _ y h.2.v163401 hT),
    le_antisymm (w885135 hℓ hG w736210 h.1 hS) (w885135 hℓ hG w736210 h.2 hT)]

theorem w704238 (hS : S ≠ 0) (hT : T ≠ 0) (hint : Integral T) :
    w602506 F ℓ G S y ≤ w602506 F ℓ G (w595371 S T) y := by
  rw [w602506, w602506, F.mul S T y hS hT]
  linarith [w805620 hℓ hG w736210 hS hT, w799273 hℓ hG w736210 hint hT]

theorem w701110 {ι : Type} [Fintype ι] [DecidableEq ι] {z : ι → v955943 V} {w : v955943 V}
    (hw : w280625 w.w401430 (w127807 fun i => (z i).w401430)) (hS : S ≠ 0) (i : ι) :
    w602506 F ℓ G (w595371 S (z i).w401430) y ≤ w602506 F ℓ G (w595371 S w.w401430) y := by
  have e : w280625 (w127807 fun j => (z j).w401430)
      (w595371 (z i).w401430 (w127807 fun j : {j // j ≠ i} => (z j).w401430)) :=
    w280625.v230986 (fun _ => Equiv.piSplitAt i _) fun x =>
      Fintype.prod_eq_mul_prod_subtype_ne (fun j => (z j).w401430 fun v => x v j) i
  have hi := w085598 hS (z i).w989443
  have hR := w388647 fun j : {j // j ≠ i} => (z j).w989443
  have E := w601326 (w109259 ⟨w356815.v419109 S, w356815.v419109 S⟩ (w601326 hw e))
    (w201461 (w235153 S (z i).w401430 _))
  rw [w475955 hℓ hG w736210 E (w085598 hi hR)]
  exact w704238 hℓ hG w736210 hi hR (Integral.w127807 fun _ => v955943.v950772 _)

end w602506

theorem w709797 (F G : Flat) (z : v955943 V) (y : V → v297605) :
    F.val (w156992 z.w401430 y) = G.val (w156992 z.w401430 y) := by
  rw [v955943.w401430, F.w127807 _ (fun _ => w842208 _), G.w127807 _ (fun _ => w842208 _)]
  refine sum_congr rfl fun i _ => ?_
  rw [F.w463904, G.w463904]
  congr 1
  rcases isEmpty_or_nonempty {v // v ∈ z.S i} with h | h
  · simp only [v412880.g, F.w995867 _ _ fun u => isEmptyElim u, G.w995867 _ _ fun u => isEmptyElim u]
  · rw [F.w385255, G.w385255]

private theorem w653839 {a b c : ℝ} (h : ∀ᶠ n : ℕ in atTop, n * a ≤ n * b + c) :
    a ≤ b := by
  by_contra! hab
  obtain ⟨n, hn, hn'⟩ := (h.and (eventually_gt_atTop ⌈c / (a - b)⌉₊)).exists
  have h1 := (div_lt_iff₀ (sub_pos.2 hab)).1 (Nat.lt_of_ceil_lt hn')
  nlinarith

private theorem w699133 {D L c : ℝ}
    (h : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, (1 - κ) * (D - κ * L) ≤ c) : D ≤ c :=
  le_of_tendsto
    (((by fun_prop : Continuous fun κ : ℝ => (1 - κ) * (D - κ * L)).tendsto' 0 D
      (by simp)).mono_left nhdsWithin_le_nhds)
    (by filter_upwards [Ioo_mem_nhdsGT one_pos] with κ hκ using h κ hκ)

private theorem w759759 {x : ℝ} (hx : 0 ≤ x) :
    ∃ R : ℕ, 0 < R ∧ x ≤ Real.log R ∧ Real.log R ≤ x + Real.log 2 := by
  have hR := Nat.ceil_pos.2 (Real.exp_pos x)
  have hR' : (0 : ℝ) < _ := Nat.cast_pos.2 hR
  refine ⟨_, hR, (Real.le_log_iff_exp_le hR').2 (Nat.le_ceil _), (Real.log_le_iff_le_exp hR').2 ?_⟩
  rw [Real.exp_add, Real.exp_log two_pos]
  linarith [Nat.ceil_lt_add_one (Real.exp_pos x).le, Real.one_le_exp hx]

section oriented
variable {w914793 Wo : V → Type} [∀ v, Fintype (w914793 v)] [∀ v, Fintype (Wo v)]
  {O : (∀ v, w914793 v × Wo v) → ℚ} {y : V → v297605} {ord : V → ℕ} {w009972 h j c G : ℝ}

private theorem w186817 (n : ℕ) : w280625 (w593968 n O) (w857491 n O) :=
  w280625.v230986 (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) fun _ => rfl

private theorem w127913 (h0 : O ≠ 0) (F : v412880 v297605) (n : ℕ) :
    F.val (w156992 (w593968 n O) y) = n * F.val (w156992 O y) := by
  have hp := w825182 h0 n
  rw [← F.pow]
  exact le_antisymm (F.mono _ _ y (w186817 n).1.v163401 (w019745 (w186817 n) hp))
    (F.mono _ _ y (w186817 n).2.v163401 hp)

private theorem w182916 {F : v412880 v297605} (h0 : O ≠ 0) (w604525 : 0 < w009972)
    (w125360 : w739545 O y (F.val (w156992 O y) - w009972) c) {n : ℕ} (hn : 1 ≤ n) :
    w739545 (w593968 n O) y (F.val (w156992 (w593968 n O) y) - w009972) (n * c) := by
  intro G' hG'
  rw [w127913 h0, w127913 h0] at hG'
  have h2 : F.val (w156992 O y) - w009972 ≤ G'.val (w156992 O y) := by
    nlinarith [(Nat.one_le_cast.2 hn : (1 : ℝ) ≤ n)]
  exact w604870 (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) (fun _ => rfl)
    (w449557.w857491 h0 (w125360 G' h2) n)

variable (C : w039973) [Nonempty V] (hO : Integral O) (h0 : O ≠ 0) (hh : w417749 O ord h)
  (w604525 : 0 < w009972) (hj : 0 ≤ j) (w125360 : w739545 O y (C.F.val (w156992 O y) - w009972) (w067307 Wo - j))
  (hG : Flat.w844658 y ≤ G) (w736210 : 0 < G) {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
include hO h0 hh w604525 hj w125360 hG w736210 hS

private theorem w905533 {κ η : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hη : Flat.w844658 y * Real.log 4 < κ * η) :
    ∀ᶠ n : ℕ in atTop, n * ((1 - κ) * ((∑ ℓ ∈ S, Real.log ℓ * w602506 C.F.tov412880 ℓ G O y) -
      κ * ∑ ℓ ∈ S, Real.log ℓ)) ≤
      n * (h + j) + (Real.log 2 + (1 - κ) * η * ∑ ℓ ∈ S, Real.log ℓ) := by
  filter_upwards [(eventually_all_finset S).2 fun ℓ hℓ => v100854 (F := C.F.tov412880)
    (hS ℓ hℓ) ((C.F.w385255 y).le.trans hG) w736210 hO h0 hκ.1, eventually_ge_atTop 1]
    with n hn hn1
  choose! b U hU using fun ℓ hℓ => hn ℓ hℓ η
  have w094317 : ∀ ℓ, w280625 (fun x : ∀ v, (Fin n → w914793 v) × (Fin n → Wo v) =>
      U ℓ fun v => (Equiv.arrowProdEquivProdArrow _ _ _).symm (x v)) (U ℓ) := fun ℓ =>
    w280625.v230986 (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) fun _ => rfl
  obtain ⟨R, hR, hR1, w043364⟩ := w759759 (mul_nonneg n.cast_nonneg hj)
  have hc : ∑ v, Real.log (Fintype.card (Fin n → Wo v)) = n * w067307 Wo := by
    simp [w067307, Fintype.card_fun, Real.log_pow, Finset.mul_sum]
  have key := w101044 C (T := w593968 n O) (fun x => hO.w857491 n _)
    (w019745 (w186817 n) (w825182 h0 n)) y (hh.w593968 n) w604525 (w182916 h0 w604525 w125360 hn1) hR
    (by rw [hc]; linarith) S hS
    (fun ℓ x => U ℓ fun v => (Equiv.arrowProdEquivProdArrow _ _ _).symm (x v)) b
    (fun ℓ hℓ => ⟨fun x => (hU ℓ hℓ).1 _, fun x => (hU ℓ hℓ).2.1 _, fun w713276 =>
      (C.F.mono _ _ y (w094317 ℓ).1.v163401 w713276).trans
        (((hU ℓ hℓ).2.2.2 ((w094317 ℓ).1.v163401.v915263 w713276)).trans_eq (by rw [w127913 h0]))⟩) hκ hη
  have hsum : n * (∑ ℓ ∈ S, Real.log ℓ * w602506 C.F.tov412880 ℓ G O y) -
      n * κ * (∑ ℓ ∈ S, Real.log ℓ) - η * ∑ ℓ ∈ S, Real.log ℓ ≤ ∑ ℓ ∈ S, b ℓ * Real.log ℓ := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun ℓ hℓ => by
      rw [w602506]
      nlinarith [mul_le_mul_of_nonneg_left (hU ℓ hℓ).2.2.1 (Real.log_natCast_nonneg ℓ)]
  nlinarith [mul_le_mul_of_nonneg_left hsum (sub_nonneg.2 hκ.2.le)]

private theorem w915413 : ∑ ℓ ∈ S, Real.log ℓ * w602506 C.F.tov412880 ℓ G O y ≤ h + j :=
  w699133 (L := ∑ ℓ ∈ S, Real.log ℓ) fun κ hκ => w653839 <|
    w905533 C hO h0 hh w604525 hj w125360 hG w736210 hS hκ (η := (Flat.w844658 y * Real.log 4 + 1) / κ)
      (by rw [mul_div_cancel₀ _ hκ.1.ne']; linarith)

end oriented

theorem v986516.w889596 (C : w039973) [Nonempty V] {T : (∀ v, X v) → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) {y : V → v297605} {ord : V → ℕ} {w009972 h j G : ℝ} (w604525 : 0 < w009972)
    (hj : 0 ≤ j) (hG : Flat.w844658 y ≤ G) (w736210 : 0 < G)
    (w574403 : v986516 T y ord h j {F | C.F.val (w156992 T y) - w009972 ≤ F.val (w156992 T y)})
    {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * w602506 C.F.tov412880 ℓ G T y ≤ h + j := by
  obtain ⟨w914793, Wo, _, _, O, w903384, hh, w125360⟩ := w574403
  have w121756 := w019745 w903384 h0
  have w107972 : ∀ F' : Flat, F'.val (w156992 O y) = F'.val (w156992 T y) := fun F' =>
    le_antisymm (F'.mono _ _ y w903384.1.v163401 w121756) (F'.mono _ _ y w903384.2.v163401 h0)
  rw [← sum_congr rfl fun (ℓ : ℕ) hℓ => congrArg (Real.log ℓ * ·)
    (w475955 (hS ℓ hℓ) ((C.F.w385255 y).le.trans hG) w736210 w903384 h0)]
  exact w915413 C (w903384.1.v950772 hT) w121756 hh w604525 hj
    (fun G' hG' => w125360 G' (by simpa only [w107972, Set.mem_setOf_eq] using hG')) hG w736210 hS

end w357961.v174784.w660918
