import P.M33989
import P.M16758
import P.M09188

set_option autoImplicit false
namespace w258468.w332925.W
open MvPolynomial Set Submodule
open w258468.W (w488775 E)
theorem w528532 {s a c : ℕ} (ha : a ≤ E (100 ^ 1) s) (hc : c ≤ E (100 ^ 1) (s + a * (2 * s + 1))) :
    (s * (2 * s + 1)) ^ s + (c + (s * (2 * s + 1)) ^ s * (a * (2 * s + 1))) ≤ E (100 ^ 2) s := by
  have s0 : ∀ j, w488775 7 j s s := fun _ => .v570375 le_rfl
  have j : w488775 7 3 s (2 * s + 1) := .v639272 (.mul .v952775 (s0 _)) (by decide)
  have m : w488775 7 101 s (a * (2 * s + 1)) := .mul (w488775.mono ha) j.mono
  have b : w488775 7 5 s ((s * (2 * s + 1)) ^ s) := .pow (.mul (s0 _) j) (s0 _)
  have c' : w488775 7 300 s c := (w488775.v987712 hc (.add (s0 _) m)).mono
  have d : w488775 7 300 s ((s * (2 * s + 1)) ^ s * (a * (2 * s + 1))) := (w488775.mul (b.mono (j' := 101)) m).mono
  exact w488775.mono (j := 302) (.add b.mono (.add c' d))
theorem v602423 (w761743 : w803620.w942037) (w676138 : w803620.w846000) (w840570 : w803620.w931621) (w413370 : w258468.W.w989175) (w361913 : w258468.W.w008321) : w258468.W.w303248 := by
  obtain ⟨a, w032096, ha⟩ := w361913
  obtain ⟨c', cc, hc⟩ := w413370
  refine ⟨_, fun s => w528532 (w032096 s) (cc _), fun s => ?_⟩
  clear w032096 cc
  intro k K _ _ _ _ fg σ _ _ z D w357546 ac _ _ M w618418 x l u x1 top _ rel w170323 w733006 m w222759 c cs
  obtain ⟨b, w698452⟩ := id x1
  obtain ⟨J, tb⟩ := v072991 w357546.tb top
  have lt : Fintype.card σ < Fintype.card (Fin M) := Fintype.card_lt_of_injective_of_notMem J tb.1.injective.of_comp (b := b) fun ⟨i, q⟩ =>
    tb.1.transcendental i (by rw [Function.comp_apply, q, w698452]; exact isAlgebraic_one)
  have w815567 := lt.trans_eq (Fintype.card_fin M)
  obtain ⟨g, w586492, hg⟩ := w733006 (l - m) (Nat.sub_pos_of_lt w222759)
  have e0 := mul_ne_zero (pow_ne_zero (2 * s) w170323.2.1) w586492
  have mem : ∀ h ∈ w803620.w296947 D m fun O => w803620.ht x O ^ c, u ^ (2 * s) * g * h ∈ w803620.w392597 D (l * (2 * s + 1)) := fun h q => w825663 w170323.2.2.1 w222759 cs hg (w803620.w106561.1 q)
  generalize (w803620.w296947 D m fun O => w803620.ht x O ^ c) = V at mem ⊢
  obtain ⟨_, rk⟩ := w995028 (w761743 k K fg σ z D w357546 _).1 e0 mem
  replace rk := (rk.trans (w170323.2.2.2 _ (Nat.succ_pos _))).trans (v952775 (w815567.le.trans w618418)).2
  have mu := v129402 (w803620.w449964.v798554.1 w170323.2.2.1 none) (2 * s + 1)
  rw [mul_comm (2 * s + 1), Option.elim_none, mul_one] at mu
  have h := ha s k K fg σ z D w357546 (w815567.le.trans w618418) (Fin M) x l u b J w170323
  simp only [w698452, div_one] at h
  obtain ⟨U, hU⟩ := w618541 rk
  choose p p0 pd w165243 using fun i => h tb.1 _ (Nat.succ_pos _) _ (mem (U i) (hU.le (subset_span (mem_range_self i)))) _ mu
  obtain ⟨D', w605472, -⟩ := (w676138 k K fg σ _ tb).1
  have hy : ∀ i, (x ∘ J) i ∈ span k (range x) := fun i => subset_span (mem_range_self _)
  obtain ⟨d, d0, hd⟩ := hc (s + a s * (2 * s + 1)) M (le_add_right w618418) _ (Nat.le_add_left _ _) k K fg σ _ D' w605472 x (range_comp_subset_range J x) top fun θ q =>
    (w885870 rel tb hy lt.le q).imp fun P r => ⟨r.1, le_add_right r.2.1, r.2.2⟩
  rw [insert_eq_of_mem x1] at hd
  obtain ⟨U', hU'⟩ := w618541 (le_add_right rk)
  refine ⟨(∏ i, aeval (x ∘ J) (p i)) * (d * (u ^ (2 * s) * g / u ^ (2 * s + 1))), mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ q => p0 i (tb.1 (q.trans (map_zero _).symm)))
    (mul_ne_zero d0 (div_ne_zero e0 (pow_ne_zero _ w170323.2.1))), U', hU', fun i => ?_⟩
  have q : U' i ∈ span k (range U) := hU.ge (hU'.le (subset_span (mem_range_self i)))
  generalize U' i = w at q ⊢
  induction q using span_induction with
  | mem w q =>
    obtain ⟨i, rfl⟩ := q
    rw [mul_assoc]
    refine all (i := i) (subset_span x1) (fun i => w132371 (subset_span x1) hy (pd i)) ?_
    rw [mul_assoc, mul_left_comm, div_mul_eq_mul_div]
    exact hd _ fun O o => w990268 (w840570 k K fg σ _ D' w605472 O o).1 (range_comp_subset_range J x) w815567 (w165243 i O o.2)
  | zero => exact (mul_zero (_ : K)).symm ▸ zero_mem _
  | add w w' _ _ q q' => exact (mul_add (_ : K) w w').symm ▸ add_mem q q'
  | smul r w _ q => exact (mul_smul_comm r (_ : K) w).symm ▸ smul_mem _ r q
end w258468.w332925.W
