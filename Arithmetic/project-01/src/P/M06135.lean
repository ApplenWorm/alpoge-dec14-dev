import P.M58304
import P.M88530

set_option autoImplicit false

namespace w299695.G
open w810138.N w439130.w611278 w439130.w611278.v281166

theorem w283915 {j R a b : ℕ} (h : Le j R a) : Le j R (a / b) := Le.v558824 (Nat.div_le_self _ _) h

def w534253 (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ n R, w524132 R → n ≤ R → f n ≤ w731930 c R

theorem w534253.v480059 {c : ℕ} {f : ℕ → ℕ} (h : w534253 c f) (k : ℕ) : w534253 (k * c) f^[k] := fun n R hR hn => by
  induction k with
  | zero => rw [zero_mul]; exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply', add_mul, one_mul, add_comm, ← w506559]
    exact h _ _ (hR.w731930 _) ih

theorem w534253.up {c : ℕ} {f : ℕ → ℕ} (h : w534253 c f) {n k R : ℕ} (hR : w524132 R) (hn : n ≤ E k R) (hc : c ≤ E k R) :
    f n ≤ E (k + 1) R := (h n _ (hR.E k) hn).trans (w249048 hc _)

theorem w387076 : w534253 99 w606751.v929462 := fun n R hR hn => by
  have e : ∀ x, w351061.w719260 3 x = 2 ^ 2 ^ 2 ^ x := fun _ => rfl
  refine (?_ : Le 99 R _) hR
  rw [w606751.v929462, e]
  repeat' first | exact Le.v570375 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702 | apply Le.max | apply Le.v121055 | apply w283915) | exact Le.v952775

theorem w503045 : w534253 (99 * (99 * (99 * 99))) w606751.size := by
  rw [w606751.size]
  exact ((w387076.v480059 99).v480059 99).v480059 99

theorem w534253.v791119 {c : ℕ} {f : ℕ → ℕ} (h : w534253 c f) : w534253 (99 + c) (w974679.v791119 f) := fun n R hR hn => by
  have h1 := h n R hR hn
  have h2 := hn.trans (w765902 c R)
  rw [← w506559]
  refine (?_ : Le 99 (w731930 c R) _) (hR.w731930 c)
  rw [w974679.v791119]
  repeat' first | exact Le.v570375 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702 | apply Le.max | apply Le.v121055 | apply w283915) | exact Le.v952775

variable {R g M n : ℕ}

theorem w517979 (hR : w524132 R) (hg : g ≤ R) : 8 * v040221 g ≤ E 1 R := w938564 hR (by
  unfold v040221
  repeat' first | exact Le.v570375 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702 | apply Le.max | apply Le.v121055 | apply w283915) | exact Le.v952775)

theorem w580827 (hR : w524132 R) (hg : g ≤ R) (hr : v040221 g ≤ R) (hn : n ≤ R) : w023402 g n * w969275 g ≤ E 1 R := w938564 hR (by
  unfold w023402 w969275 w756520 w208090 w413882 w530582 w111859
  repeat' first | exact Le.v570375 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702 | apply Le.max | apply Le.v121055 | apply w283915) | exact Le.v952775)

theorem w785350 (hR : w524132 R) (hg : g ≤ R) (hn : n ≤ R) : v989340 g n ≤ E 1 R := w938564 hR (by
  unfold v989340
  repeat' first | exact Le.v570375 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702 | apply Le.max | apply Le.v121055 | apply w283915) | exact Le.v952775)

theorem w527805 (hR : w524132 R) (hg : g ≤ R) : w134320 g ≤ E 1 R := w938564 hR (by
  unfold w134320 w945527 w019719 w586235 w600253 w975791
  repeat' first | exact Le.v570375 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702 | apply Le.max | apply Le.v121055 | apply w283915) | exact Le.v952775)

theorem w000174 {k H e C δ : ℕ} (hR : w524132 R) (hg : g ≤ R) (hM : M ≤ R) (hk : k ≤ R) (hH : H ≤ R) (he : e ≤ R)
    (hC : C ≤ R) (hδ : δ ≤ R) : w131092 g M k H e C δ ≤ E 2 R := by
  have h0 : w957111 g ≤ E 1 R := w938564 hR (by
    unfold w957111
    repeat' first | exact Le.v570375 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702 | apply Le.max | apply Le.v121055 | apply w283915) | exact Le.v952775)
  have h1 : w394733 g M (w957111 g + 2) k C ≤ E 1 R := w938564 hR (by
    unfold w394733 w948146 w957111
    repeat' first | exact Le.v570375 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702 | apply Le.max | apply Le.v121055 | apply w283915) | exact Le.v952775)
  have h2 := w718892 1 hk
  have h3 := w718892 1 hH
  have h4 := w718892 1 he
  have h5 := w718892 1 hC
  have w911673 := w718892 1 hδ
  refine v791119 (k := 1) hR ?_
  unfold w131092 w709602 w901838 w196472
  repeat' first | exact Le.v570375 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702 | apply Le.max | apply Le.v121055 | apply w283915) | exact Le.v952775

theorem w687889 (hR : w524132 R) (hg : g ≤ R) (hM : M ≤ R) : rel g M ≤ E 4 R := by
  have k : ∀ {g k H e C δ : ℕ}, Le 99 R g → Le 99 R k → Le 99 R H → Le 99 R e → Le 99 R C → Le 99 R δ →
      w131092 g M k H e C δ ≤ E 3 R := fun a b c d e f => w579519 2 1 R ▸ w000174 (hR.E 1) (w938564 hR a) (w718892 1 hM)
        (w938564 hR b) (w938564 hR c) (w938564 hR d) (w938564 hR e) (w938564 hR f)
  have h1 : w131092 g M 1 (2 ^ g) 0 (max 1 (w355307 g M)) 1 ≤ E 3 R := by
    unfold w355307 w600253
    apply k
    repeat' first | exact Le.v570375 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702 | apply Le.max | apply Le.v121055 | apply w283915) | exact Le.v952775
  have h2 : w131092 g M (w111681 g) (w448245 g) (w316664 g) (max 1 (w355307 g M)) (M ^ (2 * w957111 g)) ≤
      E 3 R := by
    unfold w355307 w600253 w448245 w316664 w111681 w957111
    apply k
    repeat' first | exact Le.v570375 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702 | apply Le.max | apply Le.v121055 | apply w283915) | exact Le.v952775
  have h3 : w131092 g M (g + 2) (w511739 g) (w632552 g) (max 1 (w355307 g M)) (M ^ g) ≤ E 3 R := by
    unfold w355307 w600253 w511739 w632552 w957111
    apply k
    repeat' first | exact Le.v570375 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702 | apply Le.max | apply Le.v121055 | apply w283915) | exact Le.v952775
  have h4 : w131092 (g + 1) M 1 (2 ^ (g + 1)) 0 (max 1 (w355307 (g + 1) M)) 1 ≤ E 3 R := by
    unfold w355307 w600253
    apply k
    repeat' first | exact Le.v570375 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702 | apply Le.max | apply Le.v121055 | apply w283915) | exact Le.v952775
  have h5 := w718892 3 hM
  refine v791119 (k := 3) hR ?_
  unfold rel w442725
  repeat' first | exact Le.v570375 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702 | apply Le.max | apply Le.v121055 | apply w283915) | exact Le.v952775

section
open w595962
variable {c : ℕ} {G : ℕ → ℕ}

theorem w043337 (hR : w524132 R) (hg : g ≤ R) : w493923 g ≤ E 1 R ∧ w748248 g (w493923 g) ≤ E 1 R := by
  refine ⟨w938564 hR ?_, w938564 hR ?_⟩
  · unfold w493923
    repeat' first | exact Le.v570375 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702 | apply Le.max | apply Le.v121055 | apply w283915) | exact Le.v952775
  · unfold w748248 w100696 w493923
    repeat' first | exact Le.v570375 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702 | apply Le.max | apply Le.v121055 | apply w283915) | exact Le.v952775

theorem w587554 (h : w534253 c G) (hR : w524132 R) (hg : g ≤ R) (hc : c ≤ E 1 R) : v160903 G g ≤ E 3 R := by
  obtain ⟨h1, h2⟩ := w043337 hR hg
  have h3 := w718892 1 hg
  refine (h.v791119.v480059 _).up (k := 2) hR (v791119 (k := 1) hR ?_) (v791119 (k := 1) hR ?_) <;>
    unfold w595962.size w427422 v929803
  all_goals repeat' first | exact Le.v570375 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702 | apply Le.max | apply Le.v121055 | apply w283915) | exact Le.v952775

theorem w873496 (h : w534253 c G) (hR : w524132 R) (hg : g ≤ R) (hc : c ≤ E 1 R) : w421336 G g ≤ E 4 R := by
  have h1 := up (k := 3) (w043337 hR hg).1
  have h2 := up (k := 3) (w043337 hR hg).2
  have h3 := w718892 3 hg
  have h4 := w587554 h hR hg hc
  refine v791119 (k := 3) hR ?_
  unfold w421336 v838020
  rw [← v160903]
  unfold w427422 v929803
  repeat' first | exact Le.v570375 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702 | apply Le.max | apply Le.v121055 | apply w283915) | exact Le.v952775

theorem w813017 (h : w534253 c G) (hR : w524132 R) (hg : g ≤ R) (hM : M ≤ R) (hc : c ≤ E 1 R) :
    w494734 G g M ≤ E 6 R ∧ w623747 G g ≤ E 6 R := by
  have h0 := w587554 h hR hg hc
  have h1 : ∑ n ∈ Finset.range (v160903 G g), G n ≤ E 5 R := v791119 (k := 4) hR (Le.v078602
    (Le.v570375 (by rw [Finset.card_range]; exact up h0))
    fun n hn => Le.v570375 (h.up hR ((Finset.mem_range.1 hn).le.trans h0) (up hc)))
  have h2 : w211005 g M (4 * (g + 1).factorial) ≤ E 5 R := up (j := 1) (w938564 hR (by
    unfold w211005 w310339 w982784 w345416 w561475 w183200
    repeat' first | exact Le.v570375 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702 | apply Le.max | apply Le.v121055 | apply w283915) | exact Le.v952775))
  have h3 := up (k := 5) h0
  refine ⟨v791119 (k := 5) hR ?_, v791119 (k := 5) hR ?_⟩
  · unfold w494734 w277889.w023460 w277889.w410792 w277889.w035161 w277889.w742928
    repeat' first | exact Le.v570375 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702 | apply Le.max | apply Le.v121055 | apply w283915) | exact Le.v952775
  · unfold w623747
    repeat' first | exact Le.v570375 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702 | apply Le.max | apply Le.v121055 | apply w283915) | exact Le.v952775

end

theorem v764192 (hR : w524132 R) : 99 * (99 * (99 * 99)) ≤ E 1 R :=
  w938564 hR (Le.mul Le.v952775 (Le.mul Le.v952775 (Le.mul Le.v952775 Le.v952775)))

theorem w671802 (hR : w524132 R) (hg : g ≤ R) (hM : M ≤ R) : w731930 3 (g + 8) ≤ E 1 R ∧ M ^ (2 * g) ≤ E 1 R := by
  rw [show w731930 3 (g + 8) = 2 ^ 2 ^ 2 ^ (g + 8) from rfl]
  refine ⟨w938564 hR ?_, w938564 hR ?_⟩
  all_goals repeat' first | exact Le.v570375 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702 | apply Le.max | apply Le.v121055 | apply w283915) | exact Le.v952775

end w299695.G
