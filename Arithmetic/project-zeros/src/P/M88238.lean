module

public import P.M18939
import P.M49674
import P.M27392
import P.M55033
import P.M53096

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem v955943.w137291 {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → v955943 V) :
    ∃ w : v955943 V, w280625 w.w401430 (w127807 fun i => (z i).w401430) :=
  w334031.w127807 fun i => w334031.w401430 (z i)

section cl
variable {F : v412880 P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G)
  (w736210 : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}
include hℓ hG w736210

set_option linter.unusedSectionVars false

theorem w799273 (hT : Integral T) (h0 : T ≠ 0) : v510590 F ℓ G T y ≤ F.val (w156992 T y) := by
  haveI := Fact.mk hℓ
  exact w909609.w799273 w736210 (n := 1) (w909609.mono w736210 (w909609.w925159 w736210 (w880083 T).1
    (w909609.v565515 (w614980.v847335 hT))) (by simp)) h0 one_pos

theorem w885135 (h : w356815 S T) (h0 : S ≠ 0) : v510590 F ℓ G S y ≤ v510590 F ℓ G T y := by
  haveI := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := w856580 w736210 (h.v163401.v915263 h0) ha
  exact (hd.w925159 w736210 (h.w857491 n)).w799273 w736210 h0 hn

theorem w805620 (hS : S ≠ 0) (hT : T ≠ 0) :
    v510590 F ℓ G (w595371 S T) y ≤ v510590 F ℓ G S y + v510590 F ℓ G T y := by
  haveI := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h2 := half_pos hε
  obtain ⟨n, hn, hS', hT'⟩ := ((eventually_gt_atTop 0).and
    ((w922645 w736210 hS (lt_add_of_pos_right (v510590 F ℓ G S y) h2)).and
    (w922645 w736210 hT (lt_add_of_pos_right (v510590 F ℓ G T y) h2)))).exists
  have := (w909609.w925159 w736210 (w186045 S T n).1 (hS'.w595371 w736210 hT')).mono w736210 (mul_add _ _ _).symm.le
  linarith [this.w799273 w736210 (w085598 hS hT) hn]

theorem w682731 (h0 : T ≠ 0) {n : ℕ} (hn : 0 < n) :
    v510590 F ℓ G (w857491 n T) y = n * v510590 F ℓ G T y := by
  haveI := Fact.mk hℓ
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_)
  · obtain ⟨m, hm, hd⟩ :=
      w856580 w736210 h0 (lt_add_of_pos_right (v510590 F ℓ G T y) (div_pos hε hn'))
    have := w909609.w925159 w736210 (S := w857491 m (w857491 n T)) (T := w857491 n (w857491 m T))
      (w356815.sub' (fun _ x i j => x j i) fun _ => Finset.prod_comm) (hd.w857491 w736210 n)
    have := (this.mono w736210 (mul_left_comm _ _ _).le).w799273 w736210 (w825182 h0 n) hm
    rwa [mul_add, mul_div_cancel₀ _ hn'.ne'] at this
  · obtain ⟨m, hm, hd⟩ := w856580 w736210 (w825182 h0 n) ha
    have := (w909609.w925159 w736210 (w019502 T m n).1 hd).w423824 w736210 h0
    exact le_of_mul_le_mul_left (by rw [← mul_assoc]; exact_mod_cast this) (Nat.cast_pos.2 hm)

private theorem w679371 (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    v510590 F ℓ G (c • T) y ≤ v510590 F ℓ G T y - padicValRat ℓ c := by
  haveI := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn, hd⟩ := w856580 w736210 h0 (lt_add_of_pos_right (v510590 F ℓ G T y) hε)
  have := (hd.smul w736210 (c ^ n)).mono w736210
    (s := n * (v510590 F ℓ G T y + ε - padicValRat ℓ c))
    (le_of_eq (by rw [padicValRat.pow]; push_cast; ring))
  rw [show c ^ n • w857491 n T = w857491 n (c • T) from funext fun _ => by
    simp [w857491, Finset.prod_mul_distrib]] at this
  linarith [this.w799273 w736210 (smul_ne_zero hc h0) hn]

theorem w009827 (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    v510590 F ℓ G (c • T) y = v510590 F ℓ G T y - padicValRat ℓ c := by
  haveI := Fact.mk hℓ
  refine le_antisymm (w679371 hℓ hG w736210 h0 hc) ?_
  have := w679371 hℓ hG w736210 (smul_ne_zero hc h0) (inv_ne_zero hc)
  rw [inv_smul_smul₀ hc, padicValRat.inv] at this
  push_cast at this
  linarith

private theorem w804654 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : w871735 A e S T)
    (h0 : S ≠ 0) :
    v510590 F ℓ G S y ≤ v510590 F ℓ G T y := by
  haveI := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := w856580 w736210 (h.v915263 h0) ha
  have := w909609.w480206 hG w736210 (h.w857491 n) (w825182 h0 n) hd
  rw [w682731 hℓ hG w736210 h0 hn] at this
  exact le_of_mul_le_mul_left this (Nat.cast_pos.2 hn)

theorem v100854 (hT : Integral T) (h0 : T ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ,
    ∃ (b : ℕ) (U : (∀ v, Fin n → Y v) → ℚ), Integral U ∧
      (∀ x, ∃ k : ℤ, w857491 n T x - U x = ℓ ^ b * k) ∧
      n * (F.val (w156992 T y) - v510590 F ℓ G T y - ε) - η ≤ b ∧
      (U ≠ 0 → F.val (w156992 U y) ≤ n * F.val (w156992 T y) - η) := by
  haveI := Fact.mk hℓ
  filter_upwards [w922645 w736210 h0 (lt_add_of_pos_right (v510590 F ℓ G T y) hε)] with n hd η
  exact (hd.v100854 hG w736210 (hT.w857491 n) _).imp fun b ⟨U, hU, hc, hb, w573381⟩ =>
    ⟨U, hU, hc, hb, fun h => (w573381 h).trans_eq (by ring)⟩

private theorem w060030 (hS : S ≠ 0) (hT : T ≠ 0) (hU : w334031 U) :
    v510590 F ℓ G (w595371 S (w595371 T U)) y ≤ v510590 F ℓ G (w595371 S T) y + F.val (w156992 U y) := by
  linarith [w885135 hℓ hG w736210 (w235153 S T U).2 (w085598 hS (w085598 hT hU.v915263)),
    w805620 hℓ hG w736210 (w085598 hS hT) hU.v915263, w799273 hℓ hG w736210 hU.v950772 hU.v915263]

omit hℓ hG w736210 in
private theorem w983114 {a : ℝ}
    (h : ∀ z : v955943 V, a ≤ v510590 F ℓ G (w595371 T z.w401430) y - F.val (w156992 z.w401430 y)) :
    a ≤ w816101 F ℓ G T y :=
  le_csInf ⟨_, ⟨0, Fin.elim0, Fin.elim0⟩, rfl⟩ (by rintro _ ⟨z, rfl⟩; exact h z)

private theorem w592287 {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → w816101 F ℓ G (T i) y < s) :
    ∃ w : v955943 V, ∀ i, T i ≠ 0 →
      v510590 F ℓ G (w595371 (T i) w.w401430) y - F.val (w156992 w.w401430 y) < s := by
  let d : ι → v955943 V → ℝ := fun i z => v510590 F ℓ G (w595371 (T i) z.w401430) y - F.val (w156992 z.w401430 y)
  have hz : ∀ i, ∃ z : v955943 V, T i ≠ 0 → d i z < s := fun i => by
    by_contra! hc
    exact (h i (hc ⟨0, Fin.elim0, Fin.elim0⟩).1).not_ge (w983114 fun z => (hc z).2)
  choose z hz using hz
  have key : ∀ i, T i ≠ 0 → ∀ a b w : v955943 V, w280625 w.w401430 (w595371 a.w401430 b.w401430) → d i w ≤ d i a :=
      fun i hi a b w e => by
    simp only [d]
    linarith [w885135 hℓ hG w736210 (w356815.w595371 (w356815.v419109 (T i)) e.1) (w085598 hi w.w989443),
      w060030 hℓ hG w736210 hi a.w989443 (w334031.w401430 b), F.v163401 e.2.v163401 y,
      F.mul _ _ y a.w989443 b.w989443]
  let r : v955943 V → v955943 V → Prop := fun a b => ∀ i, T i ≠ 0 → d i b ≤ d i a
  haveI : IsTrans (v955943 V) r := ⟨fun a b c h1 h2 i hi => (h2 i hi).trans (h1 i hi)⟩
  haveI : Nonempty (v955943 V) := ⟨⟨0, Fin.elim0, Fin.elim0⟩⟩
  have hdir : Directed r id := fun a b => by
    obtain ⟨w, e⟩ := w334031.w595371 (w334031.w401430 a) (w334031.w401430 b)
    exact ⟨w, (key · · a b w e),
      (key · · b a w ⟨e.1.trans (w641607 _ _).1, (w641607 _ _).1.trans e.2⟩)⟩
  obtain ⟨w, hw⟩ := hdir.finite_le z
  exact ⟨w, fun i hi => (hw i i hi).trans_lt (hz i hi)⟩

variable (ht : w733139 F ℓ G y)
include ht

theorem w715121 (h0 : T ≠ 0) (z : v955943 V) :
    w816101 F ℓ G T y ≤ v510590 F ℓ G (w595371 T z.w401430) y - F.val (w156992 z.w401430 y) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine csInf_le ⟨-(padicValRat ℓ (T x) : ℝ), ?_⟩ ⟨z, rfl⟩
  rintro _ ⟨w, rfl⟩
  have := w885135 hℓ hG w736210 (S := T x • w.w401430) (T := w595371 T w.w401430)
    (w356815.sub' (fun v a => (x v, a)) fun _ => by simp [w595371])
    (smul_ne_zero hx w.w989443)
  rw [w009827 hℓ hG w736210 w.w989443 hx] at this
  linarith [ht w]

private theorem w462097 (h0 : T ≠ 0) (hU : w334031 U) :
    w816101 F ℓ G T y ≤ v510590 F ℓ G (w595371 T U) y - F.val (w156992 U y) := by
  obtain ⟨w, e⟩ := hU
  linarith [w885135 hℓ hG w736210 (w356815.w595371 (w356815.v419109 T) e.1) (w085598 h0 w.w989443),
    w715121 hℓ hG w736210 ht h0 w, F.congr e y]

theorem w796168 (hT : Integral T) (h0 : T ≠ 0) : w816101 F ℓ G T y ≤ F.val (w156992 T y) := by
  let z : v955943 V := ⟨0, Fin.elim0, Fin.elim0⟩
  linarith [w715121 hℓ hG w736210 ht h0 z, F.mul T z.w401430 y h0 z.w989443,
    w799273 hℓ hG w736210 (hT.w595371 z.v950772) (w085598 h0 z.w989443)]

theorem w365585 (h0 : T ≠ 0) : w816101 F ℓ G ((ℓ : ℚ) • T) y = w816101 F ℓ G T y - 1 := by
  have w122429 : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hk (z : v955943 V) :
      v510590 F ℓ G (w595371 ((ℓ : ℚ) • T) z.w401430) y = v510590 F ℓ G (w595371 T z.w401430) y - 1 := by
    rw [show w595371 ((ℓ : ℚ) • T) z.w401430 = (ℓ : ℚ) • w595371 T z.w401430 from
        funext fun _ => by simp [w595371, mul_assoc],
      w009827 hℓ hG w736210 (w085598 h0 z.w989443) w122429, padicValRat.self hℓ.one_lt]
    simp
  refine le_antisymm (le_sub_iff_add_le.2 (w983114 fun z => ?_)) (w983114 fun z => ?_) <;>
    linarith [hk z, w715121 hℓ hG w736210 ht (smul_ne_zero w122429 h0) z, w715121 hℓ hG w736210 ht h0 z]

theorem w477938 (h : w356815 S T) (h0 : S ≠ 0) : w816101 F ℓ G S y ≤ w816101 F ℓ G T y :=
  w983114 fun z => by
    linarith [w715121 hℓ hG w736210 ht h0 z,
      w885135 hℓ hG w736210 (w356815.w595371 h (w356815.v419109 z.w401430)) (w085598 h0 z.w989443)]

theorem w456563 (hS : S ≠ 0) (hT : T ≠ 0) :
    w816101 F ℓ G (w595371 S T) y ≤ w816101 F ℓ G S y + w816101 F ℓ G T y :=
  sub_le_iff_le_add.1 <| w983114 fun z => sub_le_comm.1 <| w983114 fun w => by
    linarith [w462097 hℓ hG w736210 ht (w085598 hS hT) ((w334031.w401430 z).w595371 (w334031.w401430 w)),
      w885135 hℓ hG w736210 (S := w595371 (w595371 S T) (w595371 z.w401430 w.w401430)) (T := w595371 (w595371 S z.w401430) (w595371 T w.w401430))
        (w356815.sub' (fun _ p => ((p.1.1, p.2.1), (p.1.2, p.2.2))) fun _ => by simp only [w595371]; ring)
        (w085598 (w085598 hS hT) (w085598 z.w989443 w.w989443)),
      w805620 hℓ hG w736210 (w085598 hS z.w989443) (w085598 hT w.w989443),
      F.mul z.w401430 w.w401430 y z.w989443 w.w989443]

theorem w484540 (n : ℕ) (h0 : T ≠ 0) : w816101 F ℓ G (w857491 n T) y = n * w816101 F ℓ G T y := by
  rcases n with _ | n
  · refine le_antisymm ?_ (w983114 fun z => ?_)
    · simpa [F.pow] using
        w796168 hℓ hG w736210 ht (T := w857491 0 T) (fun _ => ⟨1, by simp [w857491]⟩) (w825182 h0 0)
    · push_cast
      linarith [ht z, w885135 hℓ hG w736210 (S := z.w401430) (T := w595371 (w857491 0 T) z.w401430)
        (w356815.sub' (fun _ a => (Fin.elim0, a)) fun _ => by simp [w595371, w857491]) z.w989443]
  have hm' : (0 : ℝ) < ↑(n + 1) := by positivity
  refine le_antisymm ((div_le_iff₀' hm').1 (w983114 fun z => ?_)) (w983114 fun z => ?_)
  · rw [div_le_iff₀ hm']
    linarith [w462097 hℓ hG w736210 ht (w825182 h0 (n + 1)) ((w334031.w401430 z).w857491 (n + 1)),
      w885135 hℓ hG w736210 (w186045 T z.w401430 (n + 1)).2
        (w085598 (w825182 h0 _) (w825182 z.w989443 _)),
      w682731 hℓ hG w736210 (w085598 h0 z.w989443) n.succ_pos, F.pow z.w401430 y (n + 1)]
  · have := mul_le_mul_of_nonneg_left (w715121 hℓ hG w736210 ht h0 z) hm'.le
    have := w682731 hℓ hG w736210 (w085598 h0 z.w989443) n.succ_pos
    have := w885135 hℓ hG w736210 (S := w857491 (n + 1) (w595371 T z.w401430))
      (T := w595371 (w857491 (n + 1) T) (w595371 z.w401430 (w857491 n z.w401430)))
      (w356815.sub' (fun _ x => (fun i => (x i).1, (x 0).2, fun j => (x j.succ).2)) fun _ => by
        simp only [w857491, w595371, Fin.prod_univ_succ, Finset.prod_mul_distrib])
      (w825182 (w085598 h0 z.w989443) _)
    push_cast at *
    linarith [w060030 hℓ hG w736210 (w825182 h0 (n + 1)) z.w989443 ((w334031.w401430 z).w857491 n),
      F.pow z.w401430 y n]

theorem w349194 {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → w816101 F ℓ G (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    w816101 F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  haveI := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨w, hw⟩ := w592287 hℓ hG w736210 T
    fun i hi => (h i hi).trans_lt (lt_add_of_pos_right s hε)
  have := w818625 w736210 (fun i => w595371 (T i) w.w401430) (s := s + ε + F.val (w156992 w.w401430 y))
    (fun i hi => by
      linarith [hw i fun h => hi (by ext; simp [h, w595371])])
    (by rw [← w562646 T w.w401430]; exact w085598 h0 w.w989443)
  rw [← w562646 T w.w401430] at this
  linarith [w715121 hℓ hG w736210 ht h0 w]

theorem w559880 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : w871735 A e S T)
    (h0 : S ≠ 0) :
    w816101 F ℓ G S y ≤ w816101 F ℓ G T y :=
  w983114 fun z => by
    obtain ⟨B, hB⟩ := h.w086816 z.w401430
    linarith [w715121 hℓ hG w736210 ht h0 z, w804654 hℓ hG w736210 hB (w085598 h0 z.w989443)]

theorem w614430 {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (U : Finset V)
    (h0 : T ≠ 0) :
    w816101 F ℓ G (w595371 T (w472680 (A := M) U)) y =
      w816101 F ℓ G T y + (F.g fun v : U => y v) * Real.log (Fintype.card M) := by
  have hu := F.w463904 (A := M) U y
  have hu0 := w842208 (A := M) U
  refine le_antisymm ?_ (w983114 fun z => ?_)
  · linarith [w456563 hℓ hG w736210 ht h0 hu0, w796168 hℓ hG w736210 ht (w376850 (A := M) U) hu0]
  · linarith [w885135 hℓ hG w736210 (w235153 T (w472680 (A := M) U) z.w401430).2
        (w085598 h0 (w085598 hu0 z.w989443)),
      w462097 hℓ hG w736210 ht h0 ((w334031.w472680 (M := M) U).w595371 (w334031.w401430 z)),
      F.mul _ _ y hu0 z.w989443]

def w832446 : w315049 V where
  val T := w816101 F ℓ G T y
  G := G
  g U := F.g fun v : U => y v
  g_nonneg _ := F.v881741 _
  w131021 U := ((w819932 F y).w131021 U).trans hG
  mono := w477938 hℓ hG w736210 ht
  w227655 := w456563 hℓ hG w736210 ht
  pow := w484540 hℓ hG w736210 ht
  sum_le T _ := w349194 hℓ hG w736210 ht T
  w954380 := w559880 hℓ hG w736210 ht
  unit := w614430 hℓ hG w736210 ht
end cl

end w357961.v174784
