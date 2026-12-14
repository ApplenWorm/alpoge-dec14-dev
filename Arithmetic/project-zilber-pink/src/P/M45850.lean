module
public import P.M36679
public import P.M29992
public import P.M91836

@[expose] public section

noncomputable section
namespace w357961.w560388
open MvPolynomial w846893
open scoped NNReal

def w220534 (m r₀ B l s κ : ℕ) (w230125 w683657 : ℝ≥0) (t : ℝ) : w016332 where
  n := m + 1
  r₀ := r₀
  B := B
  θ := t / (20 * (m + 1))
  g e := t * ((e - 1) * l - (s + 2) * e)
  w230125 := w230125
  w683657 := w683657
  γ₁ := t * ((w230125 + w683657) * (l + s) + 1)
  g₂ := t * (2 * κ + 4 - 1 / 2)
  γ₂ := t * (3 / 5 * (3 * κ + 5))
  w353116 := (t / (20 * (m + 1)) / 2) ^ Fintype.card (w846893.v973332 (w949607 (m + 1)))

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {N : ℝ}

theorem w639270 {x y : w689164 (w667447 (w300491 (ZMod (p ^ (m + 1)))))}
    (h : x.eval (w124998 p (w080701.w702044 p) (m + 1) N) ≤ y.eval (w124998 p (w080701.w702044 p) (m + 1) N)) : w375464 p (m + 1) N x y = 0 := by
  rw [w375464, w502497 h, zero_div]

theorem v011502 {K : Type} [Field K] [CharP K p] {d B : ℕ} {Ξ : (Fin d → ℤ) → w300491 ℤ} {T : Finset (Fin 7)} {θ θ' : ℝ}
    {y : w300491 (ZMod (p ^ (m + 1)))} {z : Fin d → ℤ} (hy : ∀ l, y l = (Ξ z l : ZMod (p ^ (m + 1))))
    (h : ∀ Q ∈ w271546 p (w949607 (m + 1)) K 1 N, (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) →
      Q ∈ w084218 _ K (w664217 p K (Ξ ω)) (w502878 T) (θ * N)) → Q ∈ w084218 _ K (w664217 p K (Ξ z)) (w502878 T) (θ' * N)) :
    (w689164.atom (w667447.t y T θ')).eval (w124998 p K (m + 1) N) ≤
      (up _ (w689164.v350108 (.atom (.t (Ξ 0) T θ)) ((w623496 d B).map fun ω => .atom (.t (Ξ ω) T θ)))).eval
        (w124998 p K (m + 1) N) := by
  rw [w904909, w742792]
  intro Q hQ
  have hω : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ w084218 _ K (w664217 p K (Ξ ω)) (w502878 T) (θ * N) ⊓ w722469 p _ K N := by
    intro ω hb
    have := (w224183.1 hQ).2 _ (List.mem_map.2 ⟨ω, w104246 hb, rfl⟩)
    rwa [w689164.w328088, w723365, w073237] at this
  have hO := (hω 0 fun _ => ⟨le_rfl, Int.natCast_nonneg B⟩).2
  rw [w689164.w328088, w124998, w073237, w876705 fun l _ => hy l]
  exact ⟨h Q (w266348 hO) fun ω hb => (hω ω hb).1, hO⟩

theorem w321678 {z : ℤ} (h : IsUnit (z : ZMod (p ^ (m + 1)))) : ¬ (p : ℤ) ∣ z := by
  intro hz
  have h1 := h.map (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero m)) (ZMod p))
  rw [map_intCast, (ZMod.intCast_zmod_eq_zero_iff_dvd z p).2 hz] at h1
  exact not_isUnit_zero h1

theorem w066937 {l κ δ T₁ : ℕ} {T : ℝ} (w857782 : 1 ≤ T₁) (hδ : δ ≤ κ) (hT : T₁ * (l + 1) + 20 ≤ T) :
    20 ≤ T ∧ ∃ k G G' : ℕ, (k : ℝ) * T₁ ≤ T ∧ (T - k * T₁) * l ≤ T ∧ δ * k ≤ G' ∧ δ * k + G ≤ 2 * G' ∧
      (2 * κ + 4) * T ≤ G ∧ 2 * (G' : ℝ) ≤ (3 * κ + 4) * T + 3 := by
  have h1 : (1 : ℝ) ≤ T₁ := by exact_mod_cast w857782
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have w407098 : (δ : ℝ) ≤ κ := by exact_mod_cast hδ
  have w787238 : 20 ≤ T := by nlinarith
  have hq : 0 ≤ T / T₁ := div_nonneg (by linarith) (by linarith)
  set k := ⌊T / T₁⌋₊
  set G := ⌈(2 * κ + 4) * T⌉₊
  have w578897 : (k : ℝ) * T₁ ≤ T := (le_div_iff₀ (by linarith)).1 (Nat.floor_le hq)
  have w053627 : T < (k + 1) * T₁ := (div_lt_iff₀ (by linarith)).1 (Nat.lt_floor_add_one _)
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w602379 : (k : ℝ) ≤ T := by nlinarith
  have w417284 : (2 * κ + 4) * T ≤ G := Nat.le_ceil _
  have w688451 : (G : ℝ) < (2 * κ + 4) * T + 1 := Nat.ceil_lt_add_one (by positivity)
  have hdk : (δ : ℝ) * k ≤ κ * T := mul_le_mul w407098 w602379 w532320 (Nat.cast_nonneg κ)
  have w616109 : δ * k ≤ G := by
    have : ((δ * k : ℕ) : ℝ) ≤ G := by push_cast; nlinarith
    exact_mod_cast this
  refine ⟨w787238, k, G, (δ * k + G + 1) / 2, w578897, ?_, by omega, by omega, w417284, ?_⟩
  · have : (T - k * T₁) * l ≤ T₁ * l := mul_le_mul_of_nonneg_right (by linarith) hl
    nlinarith
  · have h2 : 2 * ((δ * k + G + 1) / 2) ≤ δ * k + G + 1 := Nat.mul_div_le _ _
    have h3 : ((2 * ((δ * k + G + 1) / 2) : ℕ) : ℝ) ≤ ((δ * k + G + 1 : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h3
    nlinarith

theorem w622265 {r₀ B₀ l s κ : ℕ} {w230125 w683657 : ℝ≥0} {t : ℝ} (ha : w230125 ≤ 3 / 5) (hb : w683657 ≤ 3 / 5) (ht : 0 < t)
    (hK : t * (2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s + 1 : ℕ)) + 3 * κ + 6) = 1)
    (hN : (8 * (m + 1) ^ 2 : ℕ) * (l + 1) + 20 ≤ t * N) (hN' : (Fintype.card (w846893.v973332 (w949607 (m + 1))) : ℝ) ≤ N)
    {h : MvPolynomial (Fin 2) (w080701.w702044 p)} {δ : ℕ} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) (hδ : δ ≤ κ)
    (hc : w199037 p _ _ h ∈ w693388 p (w080701.w702044 p) m (r₀ ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ)
    (x y : ZMod (p ^ (m + 1))) (hy : IsUnit y) (hxy : IsUnit (x + y)) :
    (w220534 m r₀ B₀ l (s + 1) κ w230125 w683657 t).w353116 ≤ w375464 p (m + 1) N
      (.atom (.t ![x, y, x, y, 0, 0, 0] Finset.univ (w220534 m r₀ B₀ l (s + 1) κ w230125 w683657 t).θ))
      (up _ (w220534 m r₀ B₀ l (s + 1) κ w230125 w683657 t).k₂) := by
  set c := w220534 m r₀ B₀ l (s + 1) κ w230125 w683657 t
  obtain ⟨hu, k, G, G', w578897, w053627, w110546, w469865, hG, hG'⟩ :=
    w066937 (T₁ := 8 * (m + 1) ^ 2) (Nat.one_le_iff_ne_zero.2 (by positivity)) hδ hN
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have w595136 : 0 < N := by nlinarith
  have hθ : 0 < c.θ := by show 0 < t / (20 * (m + 1)); positivity
  have hw : 0 < c.θ * N := mul_pos hθ w595136
  have w467238 : 20 * ((m + 1) * (c.θ * N)) = t * N := by
    show 20 * ((m + 1) * (t / (20 * (m + 1)) * N)) = t * N
    field_simp
  have hw1 : c.θ * N ≤ (m + 1) * (c.θ * N) := by nlinarith
  have hKN : t * N * (2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s + 1 : ℕ)) + 3 * κ + 6) = N := by
    rw [mul_comm t N, mul_assoc, hK, mul_one]
  have w960916 : w199037 p _ _ (h ^ k) ∈ w693388 p (w080701.w702044 p) m (r₀ ^ 2) l (t * N) (s + 1) (δ * k : ℕ) := by
    have := w315870 hc k
    rw [← map_pow] at this
    refine w874264 (w093244 hl (Nat.cast_nonneg s) (by positivity) w578897 w053627) (le_of_eq (by push_cast; ring)) this
  have key : ∀ Q ∈ w240864 p (w949607 (m + 1)) (w080701.w702044 p) 1 (c.θ * N),
      w857780 p _ m G' * Q ∈ w749805 p _ _ N (c.k₂.eval (w723365 p (w080701.w702044 p) m N)) := fun Q hQ =>
    w966261 c (pow_ne_zero k h0) (hh.pow k) w110546 w469865 w960916 hw.le ha hb (by positivity)
      (fun e he _ => by
        have w681963 : (1 : ℝ) ≤ e := by exact_mod_cast he
        have h2 : (m + 1) * (c.θ * N) ≤ e * ((m + 1) * (c.θ * N)) := le_mul_of_one_le_left (by positivity) w681963
        have h3 : e * (c.θ * N) ≤ e * ((m + 1) * (c.θ * N)) := mul_le_mul_of_nonneg_left hw1 (by positivity)
        show (t * ((e - 1) * l - ((s + 1 : ℕ) + 2) * e) + 4 * c.θ) * N + 5 * c.θ * N + (e + m + 1) * (5 * c.θ * N) + 1 ≤ _
        push_cast
        nlinarith)
      (by
        show (w230125 + w683657 : ℝ) * (t * N * (l + (s + 1))) + 4 * (c.θ * N) < t * ((w230125 + w683657) * (l + (s + 1 : ℕ)) + 1) * N
        push_cast
        nlinarith)
      (by
        simp only [show c.r₀ = r₀ from rfl]
        push_cast at hKN ⊢
        nlinarith)
      (by
        show (t * (2 * κ + 4 - 1 / 2) + 2 * c.θ) * N + 3 * (c.θ * N) < G
        nlinarith)
      (by
        show 3 / 5 * (2 * (G' : ℝ)) + c.θ * N ≤ t * (3 / 5 * (3 * κ + 5)) * N
        nlinarith) hQ
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hF : ev _ _ (w128737 p (w080701.w702044 p) ![x, y, x, y, 0, 0, 0]) (w857780 p _ m G') ≠ 0 :=
    w272215 G' (w321678 (m := m) (by simpa only [Int.cast_natCast, ZMod.natCast_zmod_val, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_zero] using hy)) (w321678 (m := m) (by simpa only [Int.cast_add, Int.cast_natCast,
      ZMod.natCast_zmod_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hxy))
  have hpos : (0 : ℝ) < Module.finrank (w080701.w702044 p) (w461399 p (w949607 (m + 1)) (w080701.w702044 p) N) := by
    have hfin : {a : v174850 (w949607 (m + 1)) | v957260 p 1 a < N}.Finite :=
      (w563870 (p := p) (dep := w949607 (m + 1)) N).subset fun a (h : v957260 p 1 a < N) => le_of_lt h
    have h0 : (0 : v174850 (w949607 (m + 1))) ∈ {a : v174850 (w949607 (m + 1)) | v957260 p 1 a < N} := by
      show Finsupp.weight _ 0 < N
      rw [map_zero]
      exact w595136
    rw [Subspace.dual_finrank_eq, w037506]
    exact Nat.cast_pos.2 ((Set.ncard_pos hfin).2 ⟨0, h0⟩)
  have hr := w374063 hF key
  rw [w375464, w904909, w689164.w328088, le_div_iff₀ hpos]
  exact (w250562 hθ w595136 hN').trans hr

theorem v784864 : w090859 w375464 := by
  obtain ⟨s₀, hs₀⟩ := w626513
  refine ⟨2 * s₀ + 3, fun r₀ L w230125 w683657 _ ha _ hb => ?_⟩
  have ha' : (w230125 : ℝ) ≤ 3 / 5 := by exact_mod_cast ha
  have hb' : (w683657 : ℝ) ≤ 3 / 5 := by exact_mod_cast hb
  have hs : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg s₀
  obtain ⟨m, κ, w632393⟩ := hs₀ ⌈L⌉₊
  have w336326 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  set l := ⌈L⌉₊
  have hden : (0 : ℝ) < 2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s₀ + 1 : ℕ)) + 3 * κ + 6 := by positivity
  set t : ℝ := 1 / (2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s₀ + 1 : ℕ)) + 3 * κ + 6)
  have ht : 0 < t := one_div_pos.2 hden
  have hK : t * (2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s₀ + 1 : ℕ)) + 3 * κ + 6) = 1 := one_div_mul_cancel hden.ne'
  set M := ⌈20 * (m + 1) * ((r₀ ^ 2 : ℕ) + 1) / t⌉₊
  obtain ⟨B₁, hB₁⟩ := w079297 3 (m + 1) M
  obtain ⟨B₂, hB₂⟩ := w079297 2 (m + 1) M
  set c := w220534 m r₀ (max B₁ B₂) l (s₀ + 1) κ w230125 w683657 t
  have hθ : 0 < c.θ := by show 0 < t / (20 * (m + 1)); positivity
  have w186900 : ((r₀ ^ 2 + 1 : ℕ) : ℝ) ≤ M * c.θ := by
    push_cast
    have hM : 20 * (m + 1) * ((r₀ ^ 2 : ℕ) + 1) / t ≤ (M : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ ht] at hM
    show _ ≤ (M : ℝ) * (t / (20 * (m + 1)))
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    push_cast at hM
    linarith
  set w698149 : ℝ := (8 * (m + 1) ^ 2 : ℕ) * (l + 1) + 20
  refine ⟨c, t, l, w698149 / t + Fintype.card (w846893.v973332 (w949607 (m + 1))), (max B₁ B₂ + r₀ ^ 2 + κ + 1 : ℕ),
    rfl, rfl, rfl, Nat.succ_pos m, ht, Nat.le_ceil L, hθ, by show 0 < (c.θ / 2) ^ _; positivity, fun e he _ => ?_,
    by show 0 ≤ t * _; positivity, ?_, by show 0 ≤ t * _; positivity, ?_, fun p _ N hp hN _ => ?_⟩
  · have w681963 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    show t * ((e - 1) * l - (2 * s₀ + 3) * e) ≤ t * ((e - 1) * l - ((s₀ + 1 : ℕ) + 2) * e)
    push_cast
    exact mul_le_mul_of_nonneg_left (by nlinarith) ht.le
  · show t * ((w230125 + w683657) * (l + (s₀ + 1 : ℕ)) + 1) ≤ t * ((w230125 + w683657) * l + (2 * s₀ + 3))
    push_cast
    exact mul_le_mul_of_nonneg_left (by nlinarith) ht.le
  · show t * (3 / 5 * (3 * κ + 5)) < t * (2 * κ + 4 - 1 / 2)
    exact mul_lt_mul_of_pos_left (by linarith) ht
  have hp' : max B₁ B₂ + r₀ ^ 2 + κ + 1 ≤ p := by exact_mod_cast hp
  have w755456 : 0 < w698149 := by positivity
  have hN' : (Fintype.card (w846893.v973332 (w949607 (m + 1))) : ℝ) ≤ N := by
    have := div_pos w755456 ht
    linarith
  have w595136 : 0 < N := by
    have := div_pos w755456 ht
    have := (Nat.cast_nonneg (Fintype.card (w846893.v973332 (w949607 (m + 1)))) : (0 : ℝ) ≤ _)
    linarith
  have w744165 : w698149 ≤ t * N := by
    have : w698149 / t ≤ N := by linarith
    rw [div_le_iff₀ ht] at this
    linarith
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have w467238 : 0 < c.θ * N := mul_pos hθ w595136
  have w107972 : ∀ {d : ℕ} (z : Fin d → ZMod (p ^ (m + 1))), (fun i => (((z i).val : ℤ) : ZMod (p ^ (m + 1)))) = z :=
    fun z => funext fun i => by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨fun z z' T T' θ' hT hz _ => w639270 ?_, fun z z' T T' θ' hT hz _ => w639270 ?_,
    fun q hq z => w639270 ?_, fun v z => w639270 ?_, fun x y hy hxy => ?_⟩
  · exact w275185 hT hz
  · exact w257755 hT hz
  · have he : q.2 ≤ r₀ ^ 2 := (Finset.mem_Icc.1 (Finset.mem_product.1 (Finset.mem_filter.1 hq).1).2).2
    rw [w016332.a]
    refine v011502 (Ξ := sig q.1 q.2) (z := fun i => ((z i).val : ℤ))
      (fun l => (congrArg (fun w => sig q.1 q.2 w l) (w107972 z)).symm.trans (w249013 _ _ _ l)) fun Q hQ hω => ?_
    have hg : ∀ ω : Fin 3 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B₁) → Q ∈ w084218 _ _
        (w664217 p _ fun l => eval ω (sig q.1 q.2 X l)) (w502878 v122109) (4 * c.θ * N + c.θ * N) := fun ω hb => by
      rw [w839730, show 4 * c.θ * N + c.θ * N = 5 * c.θ * N by ring]
      exact hω ω fun i => ⟨(hb i).1, (hb i).2.trans (by exact_mod_cast le_max_left B₁ B₂)⟩
    have := hB₁ p (by omega) _ (Fin 7) (w949607 (m + 1)) (fun l => sig q.1 q.2 X l) (r₀ ^ 2 + 1) v122109 N (c.θ * N)
      (4 * c.θ * N) Q (w504630 m) (fun l => (w789754 _ _ l).trans (by omega)) w467238
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right w186900 w595136.le) hQ hg (fun i => ((z i).val : ℤ))
    rwa [w839730] at this
  · rw [w016332.d]
    refine v011502 (Ξ := w660062 v) (z := fun i => ((z i).val : ℤ))
      (fun l => (congrArg (fun w => w660062 v w l) (w107972 z)).symm.trans (w604361 _ _ l)) fun Q hQ hω => ?_
    have hg : ∀ ω : Fin 2 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B₂) → Q ∈ w084218 _ _
        (w664217 p _ fun l => eval ω (w660062 v X l)) (w502878 Finset.univ) (2 * c.θ * N + c.θ * N) := fun ω hb => by
      rw [w004837, show 2 * c.θ * N + c.θ * N = 3 * c.θ * N by ring]
      exact hω ω fun i => ⟨(hb i).1, (hb i).2.trans (by exact_mod_cast le_max_right B₁ B₂)⟩
    have := hB₂ p (by omega) _ (Fin 7) (w949607 (m + 1)) (fun l => w660062 v X l) 1 Finset.univ N (c.θ * N)
      (2 * c.θ * N) Q (w504630 m) (w892236 v) w467238
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((by simp : ((1 : ℕ) : ℝ) ≤ ((r₀ ^ 2 + 1 : ℕ) : ℝ)).trans w186900) w595136.le) hQ hg (fun i => ((z i).val : ℤ))
    rwa [w004837] at this
  · obtain ⟨h, δ, h0, hh, hδ, hc⟩ := w632393 p (w080701.w702044 p) (r₀ ^ 2) (by omega) (by omega)
    exact w622265 ha hb ht hK w744165 hN' h0 hh hδ hc x y hy hxy

end w357961.w560388
