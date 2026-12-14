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
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem v955943.w137291 {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → v955943 V) :
    ∃ w : v955943 V, w280625 w.w401430 (w127807 fun i => (z i).w401430) := w334031.w127807 fun i => .w401430 (z i)

section cl
variable {F : v412880 P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G) (w736210 : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}
include hℓ hG w736210

set_option linter.unusedSectionVars false

theorem w799273 (hT : Integral T) (h0 : T ≠ 0) : v510590 F ℓ G T y ≤ F.val (w156992 T y) := by
  have := Fact.mk hℓ
  refine w909609.w799273 w736210 ?_ h0 one_pos
  simpa [F.pow] using w909609.v565515 (F := F) (G := G) (y := y) (w614980.v847335 (ℓ := ℓ) (hT.w857491 1))

theorem w885135 (h : w356815 S T) (h0 : S ≠ 0) : v510590 F ℓ G S y ≤ v510590 F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := w856580 w736210 (h.v163401.v915263 h0) ha
  exact (hd.w925159 w736210 (h.w857491 n)).w799273 w736210 h0 hn

theorem w805620 (hS : S ≠ 0) (hT : T ≠ 0) : v510590 F ℓ G (w595371 S T) y ≤ v510590 F ℓ G S y + v510590 F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_add_of_forall_lt fun a ha b hb => ?_
  obtain ⟨n, hn, h1, h2⟩ :=
    ((eventually_gt_atTop 0).and ((w922645 w736210 hS ha).and (w922645 w736210 hT hb))).exists
  exact w909609.w799273 w736210 (mul_add (n : ℝ) a b ▸ (h1.w595371 w736210 h2).w925159 w736210 (w186045 S T n).1) (w085598 hS hT) hn

theorem w682731 (h0 : T ≠ 0) {n : ℕ} (hn : 0 < n) : v510590 F ℓ G (w857491 n T) y = n * v510590 F ℓ G T y := by
  have := Fact.mk hℓ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine le_antisymm ?_ (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_)
  · rw [← div_le_iff₀' hn']
    refine le_of_forall_gt_imp_ge_of_dense fun a ha => (div_le_iff₀' hn').2 ?_
    obtain ⟨m, hm, hd⟩ := w856580 w736210 h0 ha
    refine w909609.w799273 w736210 ?_ (w825182 h0 n) hm
    rw [mul_left_comm]
    exact (hd.w857491 w736210 n).w925159 w736210
      (w356815.sub' (T := w857491 n (w857491 m T)) (fun _ x i j => x j i) fun _ => Finset.prod_comm)
  · obtain ⟨m, hm, hd⟩ := w856580 w736210 (w825182 h0 n) ha
    have := (hd.w925159 w736210 (w019502 T m n).1).w423824 w736210 h0
    rw [Nat.cast_mul, mul_assoc] at this
    exact le_of_mul_le_mul_left this (by exact_mod_cast hm)

private theorem w679371 (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    v510590 F ℓ G (c • T) y ≤ v510590 F ℓ G T y - padicValRat ℓ c := by
  have := Fact.mk hℓ
  rw [le_sub_iff_add_le]
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => le_sub_iff_add_le.1 ?_
  obtain ⟨n, hn, hd⟩ := w856580 w736210 h0 ha
  refine w909609.w799273 w736210 ?_ (smul_ne_zero hc h0) hn
  rw [show w857491 n (c • T) = c ^ n • w857491 n T from funext fun _ => by simp [w857491, prod_mul_distrib], mul_sub]
  simpa [padicValRat.pow] using hd.smul w736210 (c ^ n)

theorem w009827 (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) : v510590 F ℓ G (c • T) y = v510590 F ℓ G T y - padicValRat ℓ c := by
  have := Fact.mk hℓ
  refine le_antisymm (w679371 hℓ hG w736210 h0 hc) ?_
  have := w679371 hℓ hG w736210 (smul_ne_zero hc h0) (inv_ne_zero hc)
  rw [inv_smul_smul₀ hc, padicValRat.inv, Int.cast_neg] at this
  linarith

private theorem w804654 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : w871735 A e S T) (h0 : S ≠ 0) :
    v510590 F ℓ G S y ≤ v510590 F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := w856580 w736210 (h.v915263 h0) ha
  have := hd.w480206 hG w736210 (h.w857491 n) (w825182 h0 n)
  rw [w682731 hℓ hG w736210 h0 hn] at this
  exact le_of_mul_le_mul_left this (by exact_mod_cast hn)

theorem v100854 (hT : Integral T) (h0 : T ≠ 0) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ η : ℝ,
    ∃ (b : ℕ) (U : (∀ v, Fin n → Y v) → ℚ), Integral U ∧ (∀ x, ∃ k : ℤ, w857491 n T x - U x = ℓ ^ b * k) ∧
      n * (F.val (w156992 T y) - v510590 F ℓ G T y - ε) - η ≤ b ∧
      (U ≠ 0 → F.val (w156992 U y) ≤ n * F.val (w156992 T y) - η) := by
  have := Fact.mk hℓ
  filter_upwards [w922645 (F := F) (ℓ := ℓ) (y := y) w736210 h0 (lt_add_of_pos_right _ hε)] with n hn η
  obtain ⟨b, U, hU, hc, hb, w573381⟩ :=
    hn.v100854 hG w736210 (hT.w857491 n) (n * (F.val (w156992 T y) - v510590 F ℓ G T y - ε) - η)
  exact ⟨b, U, hU, hc, hb, fun h => (w573381 h).trans_eq (by ring)⟩

private theorem w060030 (hS : S ≠ 0) (hT : T ≠ 0) (hU : w334031 U) :
    v510590 F ℓ G (w595371 S (w595371 T U)) y ≤ v510590 F ℓ G (w595371 S T) y + F.val (w156992 U y) :=
  (w885135 hℓ hG w736210 (w235153 S T U).2 (w085598 hS (w085598 hT hU.v915263))).trans
    ((w805620 hℓ hG w736210 (w085598 hS hT) hU.v915263).trans
      (add_le_add le_rfl (w799273 hℓ hG w736210 hU.v950772 hU.v915263)))

omit hℓ hG w736210 in
private theorem w983114 {a : ℝ} (h : ∀ z : v955943 V, a ≤ v510590 F ℓ G (w595371 T z.w401430) y - F.val (w156992 z.w401430 y)) :
    a ≤ w816101 F ℓ G T y :=
  le_csInf ⟨_, ⟨0, Fin.elim0, Fin.elim0⟩, rfl⟩ fun _ ⟨z, hz⟩ => hz ▸ h z

private theorem w592287 {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → w816101 F ℓ G (T i) y < s) :
    ∃ w : v955943 V, ∀ i, T i ≠ 0 → v510590 F ℓ G (w595371 (T i) w.w401430) y - F.val (w156992 w.w401430 y) < s := by
  let d (i : ι) (z : v955943 V) : ℝ := v510590 F ℓ G (w595371 (T i) z.w401430) y - F.val (w156992 z.w401430 y)
  have hz (i : ι) : ∃ z : v955943 V, T i ≠ 0 → d i z < s := by
    by_contra hno
    push Not at hno
    exact (h i (hno ⟨0, Fin.elim0, Fin.elim0⟩).1).not_ge (w983114 fun z => (hno z).2)
  choose z hz using hz
  have key {z z' w : v955943 V} (hw : w280625 w.w401430 (w595371 z.w401430 z'.w401430)) (i : ι) (hi : T i ≠ 0) : d i w ≤ d i z := by
    have h1 := w885135 hℓ hG w736210 ((w356815.v419109 (T i)).w595371 hw.1) (w085598 hi w.w989443)
    have h2 := w060030 hℓ hG w736210 hi z.w989443 (.w401430 z')
    have h3 := (F.congr hw y).trans (F.mul _ _ y z.w989443 z'.w989443)
    simp only [d]
    linarith
  have : IsTrans (v955943 V) fun z w => ∀ i, T i ≠ 0 → d i w ≤ d i z :=
    ⟨fun _ _ _ h h' i hi => (h' i hi).trans (h i hi)⟩
  have : Nonempty (v955943 V) := ⟨⟨0, Fin.elim0, Fin.elim0⟩⟩
  have hdir : Directed (fun z w : v955943 V => ∀ i, T i ≠ 0 → d i w ≤ d i z) id := fun z z' =>
    let ⟨w, hw⟩ := (w334031.w401430 z).w595371 (.w401430 z')
    ⟨w, key hw, key ⟨hw.1.trans (w641607 _ _).1, (w641607 _ _).1.trans hw.2⟩⟩
  obtain ⟨w, hw⟩ := hdir.finite_le z
  exact ⟨w, fun i hi => (hw i i hi).trans_lt (hz i hi)⟩

variable (ht : w733139 F ℓ G y)
include ht

theorem w715121 (h0 : T ≠ 0) (z : v955943 V) :
    w816101 F ℓ G T y ≤ v510590 F ℓ G (w595371 T z.w401430) y - F.val (w156992 z.w401430 y) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine csInf_le ⟨-(padicValRat ℓ (T x) : ℝ), ?_⟩ ⟨z, rfl⟩
  rintro _ ⟨w, rfl⟩
  have h := w885135 hℓ hG w736210 (S := T x • w.w401430) (T := w595371 T w.w401430) (w356815.sub' (fun v a => (x v, a)) fun _ => rfl)
    (smul_ne_zero hx w.w989443)
  rw [w009827 hℓ hG w736210 w.w989443 hx] at h
  linarith [ht w]

private theorem w462097 (h0 : T ≠ 0) (hU : w334031 U) :
    w816101 F ℓ G T y ≤ v510590 F ℓ G (w595371 T U) y - F.val (w156992 U y) := by
  obtain ⟨w, hw⟩ := hU
  rw [← F.congr hw y]
  exact (w715121 hℓ hG w736210 ht h0 w).trans
    (sub_le_sub_right (w885135 hℓ hG w736210 ((w356815.v419109 T).w595371 hw.1) (w085598 h0 w.w989443)) _)

theorem w796168 (hT : Integral T) (h0 : T ≠ 0) : w816101 F ℓ G T y ≤ F.val (w156992 T y) := by
  let z : v955943 V := ⟨0, Fin.elim0, Fin.elim0⟩
  have h := w799273 hℓ hG w736210 (hT.w595371 z.v950772) (w085598 h0 z.w989443)
  rw [F.mul _ _ y h0 z.w989443] at h
  linarith [w715121 hℓ hG w736210 ht h0 z]

theorem w365585 (h0 : T ≠ 0) : w816101 F ℓ G ((ℓ : ℚ) • T) y = w816101 F ℓ G T y - 1 := by
  have hc : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne_zero
  have key (z : v955943 V) : v510590 F ℓ G (w595371 ((ℓ : ℚ) • T) z.w401430) y = v510590 F ℓ G (w595371 T z.w401430) y - 1 := by
    rw [show w595371 ((ℓ : ℚ) • T) z.w401430 = (ℓ : ℚ) • w595371 T z.w401430 from funext fun _ => mul_assoc _ _ _,
      w009827 hℓ hG w736210 (w085598 h0 z.w989443) hc, padicValRat.self hℓ.one_lt, Int.cast_one]
  refine le_antisymm (le_sub_iff_add_le.2 (w983114 fun z => ?_)) (w983114 fun z => ?_)
  · linarith [w715121 hℓ hG w736210 ht (smul_ne_zero hc h0) z, key z]
  · linarith [w715121 hℓ hG w736210 ht h0 z, key z]

theorem w477938 (h : w356815 S T) (h0 : S ≠ 0) : w816101 F ℓ G S y ≤ w816101 F ℓ G T y :=
  w983114 fun z => (w715121 hℓ hG w736210 ht h0 z).trans
    (sub_le_sub_right (w885135 hℓ hG w736210 (h.w595371 (w356815.v419109 _)) (w085598 h0 z.w989443)) _)

theorem w456563 (hS : S ≠ 0) (hT : T ≠ 0) :
    w816101 F ℓ G (w595371 S T) y ≤ w816101 F ℓ G S y + w816101 F ℓ G T y := by
  refine sub_le_iff_le_add.1 (w983114 fun z => sub_le_comm.1 (w983114 fun w => ?_))
  have h1 := w462097 hℓ hG w736210 ht (w085598 hS hT) ((w334031.w401430 z).w595371 (.w401430 w))
  have h2 := w885135 hℓ hG w736210 (S := w595371 (w595371 S T) (w595371 z.w401430 w.w401430)) (T := w595371 (w595371 S z.w401430) (w595371 T w.w401430))
    (w356815.sub' (fun _ a => ((a.1.1, a.2.1), (a.1.2, a.2.2))) fun _ => mul_mul_mul_comm _ _ _ _)
    (w085598 (w085598 hS hT) (w085598 z.w989443 w.w989443))
  have h3 := w805620 hℓ hG w736210 (w085598 hS z.w989443) (w085598 hT w.w989443)
  rw [F.mul _ _ y z.w989443 w.w989443] at h1
  linarith

theorem w484540 (n : ℕ) (h0 : T ≠ 0) : w816101 F ℓ G (w857491 n T) y = n * w816101 F ℓ G T y := by
  rcases n with _ | n
  · rw [Nat.cast_zero, zero_mul]
    refine le_antisymm ?_ (w983114 fun z => sub_nonneg.2 ((ht z).trans (w885135 hℓ hG w736210 ?_ z.w989443)))
    · simpa [F.pow] using w796168 hℓ hG w736210 ht (T := w857491 0 T) (fun _ => ⟨1, by simp [w857491]⟩) (w825182 h0 0)
    · exact w356815.sub' (fun _ a => (Fin.elim0, a)) fun _ => by simp [w595371, w857491]
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hp (z : v955943 V) := w682731 hℓ hG w736210 (w085598 h0 z.w989443) n.succ_pos
  refine le_antisymm ((div_le_iff₀' hn).1 (w983114 fun z => (div_le_iff₀' hn).2 ?_)) (w983114 fun z => ?_)
  ·
    have h1 := w462097 hℓ hG w736210 ht (w825182 h0 (n + 1)) ((w334031.w401430 z).w857491 (n + 1))
    have h2 := w885135 hℓ hG w736210 (w186045 T z.w401430 (n + 1)).2
      (w085598 (w825182 h0 _) (w825182 z.w989443 _))
    rw [F.pow] at h1
    linarith [hp z]
  ·
    have h1 := mul_le_mul_of_nonneg_left (w715121 hℓ hG w736210 ht h0 z) hn.le
    have h2 := w885135 hℓ hG w736210 (S := w857491 (n + 1) (w595371 T z.w401430)) (T := w595371 (w857491 (n + 1) T) (w595371 z.w401430 (w857491 n z.w401430)))
      ((w186045 T z.w401430 (n + 1)).1.trans ((w356815.v419109 _).w595371
        (w356815.sub' (fun _ a => (a 0, fun i => a i.succ)) fun _ => Fin.prod_univ_succ _)))
      (w825182 (w085598 h0 z.w989443) _)
    have h3 := w060030 hℓ hG w736210 (w825182 h0 (n + 1)) z.w989443 ((w334031.w401430 z).w857491 n)
    rw [F.pow] at h3
    have h4 := hp z
    push_cast at h1 h4 ⊢
    linarith

theorem w349194 {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → w816101 F ℓ G (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    w816101 F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  have := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨w, hw⟩ := w592287 hℓ hG w736210 T fun i hi => (h i hi).trans_lt (lt_add_of_pos_right s hε)
  have h1 := w715121 hℓ hG w736210 ht h0 w
  have h2 := w818625 (F := F) (ℓ := ℓ) (y := y) w736210 (fun i => w595371 (T i) w.w401430) (s := s + ε + F.val (w156992 w.w401430 y))
    (fun i hi => (sub_lt_iff_lt_add.1 (hw i fun h => hi (funext fun _ => by simp [w595371, h]))).le)
    (w562646 T w.w401430 ▸ w085598 h0 w.w989443)
  rw [w562646] at h1
  linarith

theorem w559880 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : w871735 A e S T) (h0 : S ≠ 0) :
    w816101 F ℓ G S y ≤ w816101 F ℓ G T y :=
  w983114 fun z =>
    let ⟨_, hB⟩ := h.w086816 z.w401430
    (w715121 hℓ hG w736210 ht h0 z).trans
      (sub_le_sub_right (w804654 hℓ hG w736210 hB (w085598 h0 z.w989443)) _)

theorem w614430 {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (U : Finset V) (h0 : T ≠ 0) :
    w816101 F ℓ G (w595371 T (w472680 (A := M) U)) y =
      w816101 F ℓ G T y + (F.g fun v : U => y v) * Real.log (Fintype.card M) := by
  have hU : w334031 (w472680 (A := M) U) := .w472680 U
  rw [← F.w463904]
  refine le_antisymm ((w456563 hℓ hG w736210 ht h0 hU.v915263).trans
    (add_le_add le_rfl (w796168 hℓ hG w736210 ht hU.v950772 hU.v915263))) (w983114 fun z => ?_)
  have h1 := w462097 hℓ hG w736210 ht h0 (hU.w595371 (.w401430 z))
  have h2 := w885135 hℓ hG w736210 (w235153 T (w472680 (A := M) U) z.w401430).2
    (w085598 h0 (w085598 hU.v915263 z.w989443))
  rw [F.mul _ _ y hU.v915263 z.w989443] at h1
  linarith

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
