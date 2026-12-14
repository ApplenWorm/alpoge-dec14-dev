module

public import P.M94061
public import P.M31534

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w660918
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section w602506
variable {P : Type}

def w602506 (F : v412880 P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ := F.val (w156992 T y) - v510590 F ℓ G T y

variable {F : v412880 P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G) (w736210 : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
include hℓ hG w736210

theorem w475955 (h : w280625 S T) (hT : T ≠ 0) : w602506 F ℓ G S y = w602506 F ℓ G T y := by
  rw [w602506, w602506, F.congr h,
    le_antisymm (w885135 hℓ hG w736210 h.1 (w019745 h hT)) (w885135 hℓ hG w736210 h.2 hT)]

theorem w704238 (hS : S ≠ 0) (hT : T ≠ 0) (hint : Integral T) :
    w602506 F ℓ G S y ≤ w602506 F ℓ G (w595371 S T) y := by
  rw [w602506, w602506, F.mul _ _ y hS hT]
  linarith [w805620 hℓ hG w736210 hS hT, w799273 hℓ hG w736210 hint hT]

theorem w701110 {ι : Type} [Fintype ι] [DecidableEq ι] {z : ι → v955943 V} {w : v955943 V}
    (hw : w280625 w.w401430 (w127807 fun i => (z i).w401430)) (hS : S ≠ 0) (i : ι) :
    w602506 F ℓ G (w595371 S (z i).w401430) y ≤ w602506 F ℓ G (w595371 S w.w401430) y := by
  let r := w127807 fun k : {k // k ≠ i} => (z k).w401430
  have hr : r ≠ 0 := w388647 fun k => (z k).w989443
  have hsplit : w280625 (w127807 fun i => (z i).w401430) (w595371 (z i).w401430 r) :=
    w280625.v230986 (fun _ => Equiv.piSplitAt i _) fun _ => Fintype.prod_eq_mul_prod_subtype_ne _ i
  have he : w280625 (w595371 (w595371 S (z i).w401430) r) (w595371 S w.w401430) := w601326 (w235153 ..)
    (w109259 ⟨w356815.v419109 S, w356815.v419109 S⟩ (w201461 (w601326 hw hsplit)))
  rw [← w475955 hℓ hG w736210 he (w085598 hS w.w989443)]
  exact w704238 hℓ hG w736210 (w085598 hS (z i).w989443) hr (Integral.w127807 fun k => (z k).v950772)

end w602506

theorem w709797 (F G : Flat) (z : v955943 V) (y : V → v297605) : F.val (w156992 z.w401430 y) = G.val (w156992 z.w401430 y) := by
  rw [v955943.w401430, F.w127807 _ fun _ => w842208 _, G.w127807 _ fun _ => w842208 _]
  refine sum_congr rfl fun i _ => ?_
  rw [F.w463904, G.w463904]
  rcases isEmpty_or_nonempty (z.S i) with hS | hS
  · rw [v412880.g, v412880.g, F.w995867 _ _ fun u => hS.elim u, G.w995867 _ _ fun u => hS.elim u]
  · rw [F.w385255, G.w385255]

private theorem w653839 {a b c : ℝ} (h : ∀ᶠ n : ℕ in atTop, n * a ≤ n * b + c) : a ≤ b := by
  by_contra! hab
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * (a - b)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hab)
  obtain ⟨n, h1, h2⟩ := (h.and (hlim.eventually_gt_atTop c)).exists
  linarith

private theorem w699133 {D L c : ℝ} (h : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, (1 - κ) * (D - κ * L) ≤ c) : D ≤ c := by
  have hlim : Tendsto (fun κ : ℝ => (1 - κ) * (D - κ * L)) (𝓝[>] 0) (𝓝 ((1 - 0) * (D - 0 * L))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 0)
  simpa using le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT one_pos) h)

private theorem w759759 {x : ℝ} (hx : 0 ≤ x) :
    ∃ R : ℕ, 0 < R ∧ x ≤ Real.log R ∧ Real.log R ≤ x + Real.log 2 := by
  have h1 := Nat.le_ceil (Real.exp x)
  have h2 := (Nat.ceil_lt_add_one (Real.exp_pos x).le).le
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := (Real.exp_pos x).trans_le h1
  refine ⟨⌈Real.exp x⌉₊, by exact_mod_cast hpos, (Real.le_log_iff_exp_le hpos).2 h1,
    (Real.log_le_iff_le_exp hpos).2 ?_⟩
  rw [Real.exp_add, Real.exp_log two_pos]
  linarith [Real.one_le_exp hx]

section oriented
variable {w914793 Wo : V → Type} [∀ v, Fintype (w914793 v)] [∀ v, Fintype (Wo v)] {O : (∀ v, w914793 v × Wo v) → ℚ}
  {y : V → v297605} {ord : V → ℕ} {w009972 h j c G : ℝ}

private def w342961 (n : ℕ) (v : V) : (Fin n → w914793 v) × (Fin n → Wo v) ≃ (Fin n → w914793 v × Wo v) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (w914793 v)] [∀ v, Fintype (Wo v)] in
private theorem w472271 (n : ℕ) (x) : w593968 n O x = w857491 n O fun v => w342961 n v (x v) := rfl

private theorem w127913 (F : v412880 v297605) (n : ℕ) : F.val (w156992 (w593968 n O) y) = n * F.val (w156992 O y) := by
  rw [F.congr (w280625.v230986 _ (w472271 n)), F.pow]

private theorem w182916 {F : v412880 v297605} (h0 : O ≠ 0) (w604525 : 0 < w009972) (w125360 : w739545 O y (F.val (w156992 O y) - w009972) c)
    {n : ℕ} (hn : 1 ≤ n) : w739545 (w593968 n O) y (F.val (w156992 (w593968 n O) y) - w009972) (n * c) := by
  intro G hG
  refine w604870 _ (w472271 n) ((w125360 G ?_).w857491 h0 n)
  rw [w127913, w127913] at hG
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_contra! hlt
  nlinarith

omit [DecidableEq V] in
private theorem w835602 (n : ℕ) : w067307 (fun v => Fin n → Wo v) = n * w067307 Wo := by
  simp [w067307, mul_sum]

variable (C : w039973) [Nonempty V] (hO : Integral O) (h0 : O ≠ 0) (hh : w417749 O ord h) (w604525 : 0 < w009972)
  (hj : 0 ≤ j) (w125360 : w739545 O y (C.F.val (w156992 O y) - w009972) (w067307 Wo - j)) (hG : Flat.w844658 y ≤ G) (w736210 : 0 < G)
  {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
include hO h0 hh w604525 hj w125360 hG w736210 hS

private theorem w905533 {κ η : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.w844658 y * Real.log 4 < κ * η) :
    ∀ᶠ n : ℕ in atTop, (1 - κ) * ∑ ℓ ∈ S, Real.log ℓ * (n * (w602506 C.F.tov412880 ℓ G O y - κ) - η) ≤
      n * (h + j) + Real.log 2 := by
  have hg : C.F.g y ≤ G := (C.F.w385255 y).trans_le hG
  have w264725 := (eventually_all_finset S).2 fun ℓ hℓ => v174784.v100854 (hS ℓ hℓ) hg w736210 hO h0 hκ.1
  filter_upwards [w264725, eventually_ge_atTop 1] with n hn hn1
  choose! b U hU w963259 hb w107972 using fun ℓ hℓ => hn ℓ hℓ η
  obtain ⟨R, hR, w800715, w974735⟩ := w759759 (mul_nonneg n.cast_nonneg hj)
  have he := w280625.v230986 _ (w472271 (O := O) n)
  have core := w101044 C (he.1.v950772 (hO.w857491 n)) (w019745 he (w825182 h0 n)) y (hh.w593968 n) w604525
    (w182916 h0 w604525 w125360 hn1) hR ((w835602 n).trans_le (by linarith)) S hS
    (fun ℓ x => U ℓ fun v => w342961 n v (x v)) b (η := η)
    (fun ℓ hℓ => ⟨fun _ => hU ℓ hℓ _, fun _ => w963259 ℓ hℓ _, fun w713276 => ?_⟩) hκ hη
  · have hsum : ∑ ℓ ∈ S, Real.log ℓ * (n * (w602506 C.F.tov412880 ℓ G O y - κ) - η) ≤ ∑ ℓ ∈ S, b ℓ * Real.log ℓ :=
      sum_le_sum fun ℓ hℓ => (mul_le_mul_of_nonneg_left (hb ℓ hℓ) (Real.log_natCast_nonneg ℓ)).trans_eq (mul_comm ..)
    linarith [mul_le_mul_of_nonneg_left hsum (sub_pos.2 hκ.2).le]
  · have hU' : w280625 (fun x => U ℓ fun v => w342961 n v (x v)) (U ℓ) := w280625.v230986 _ fun _ => rfl
    rw [C.F.congr hU', w127913]
    exact w107972 ℓ hℓ (hU'.1.v163401.v915263 w713276)

private theorem w889596 : ∑ ℓ ∈ S, Real.log ℓ * w602506 C.F.tov412880 ℓ G O y ≤ h + j := by
  refine w699133 (L := ∑ ℓ ∈ S, Real.log ℓ) fun κ hκ => ?_
  let η := (Flat.w844658 y * Real.log 4 + 1) / κ
  have hη : Flat.w844658 y * Real.log 4 < κ * η := by
    rw [mul_div_cancel₀ _ hκ.1.ne']
    exact lt_add_one _
  refine w653839 (c := Real.log 2 + (1 - κ) * (η * ∑ ℓ ∈ S, Real.log ℓ))
    ((w905533 C hO h0 hh w604525 hj w125360 hG w736210 hS hκ hη).mono fun n hn => ?_)
  have hsum : ∑ ℓ ∈ S, Real.log ℓ * (n * (w602506 C.F.tov412880 ℓ G O y - κ) - η) =
      n * (∑ ℓ ∈ S, Real.log ℓ * w602506 C.F.tov412880 ℓ G O y - κ * ∑ ℓ ∈ S, Real.log ℓ) -
        η * ∑ ℓ ∈ S, Real.log ℓ := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun ℓ _ => by ring
  rw [hsum] at hn
  linarith

end oriented

theorem v986516.w889596 (C : w039973) [Nonempty V] {T : (∀ v, X v) → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) {y : V → v297605} {ord : V → ℕ} {w009972 h j G : ℝ} (w604525 : 0 < w009972) (hj : 0 ≤ j) (hG : Flat.w844658 y ≤ G)
    (w736210 : 0 < G) (w574403 : v986516 T y ord h j {F | C.F.val (w156992 T y) - w009972 ≤ F.val (w156992 T y)})
    {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) : ∑ ℓ ∈ S, Real.log ℓ * w602506 C.F.tov412880 ℓ G T y ≤ h + j := by
  obtain ⟨w914793, Wo, _, _, O, he, hh, w125360⟩ := w574403
  have w266023 : w739545 O y (C.F.val (w156992 O y) - w009972) (w067307 Wo - j) := fun F hF =>
    w125360 F (by rwa [C.F.congr he, F.congr he] at hF)
  refine le_of_eq_of_le (sum_congr rfl fun ℓ hℓ => ?_)
    (w660918.w889596 C (he.1.v950772 hT) (w019745 he h0) hh w604525 hj w266023 hG w736210 hS)
  rw [w475955 (hS ℓ hℓ) ((C.F.w385255 y).trans_le hG) w736210 he h0]

end w357961.v174784.w660918
