import P.M48986
import P.M17339
import P.M46042
import P.M50633
import P.M86318

set_option autoImplicit false
noncomputable section
namespace w399838.v683949
open w581521 w693945 w764516 Matrix
open J (v124077)
section
variable (F : ℕ → ℕ) (S : w911996)
def w443455 : Prop := ∀ D D' R, w424436.v782114 R D → w424436.v782114 R D' → ∃ n ≤ F R, ∀ j R', R ≤ R' → j ≤ R' → w597595 (F R') (w803234 D D' n j)
def w684660 : Prop := ∀ D U R, w424436.w488272 R D U → w597595 (F R) (w778508 S D U)
def w197590 : Prop := ∀ D D' U U' f R, w424436.v782114 R D → w424436.w488272 R D U → w424436.w488272 R D' U' → f ≤ R → w597595 (F R) (w099383 S D D' U U' f)
def w968768 : Prop := ∀ D D' U U' R, w424436.v782114 R D → w424436.v782114 R D' → w424436.w488272 R D U → w424436.w488272 R D' U' → w597595 (F R) (w981233 S D D' U U')
end
variable {F : ℕ → ℕ} {S : w911996} {D : w063846} {R : ℕ}
theorem v310244 {U} (h : w424436.w488272 R D U) : w224615 D R := let ⟨_, _, _, a, _⟩ := h; a.1
theorem w948081 (w085426 : X.w064892) (h : w412101 S) (g : w265480 F) (i : X.w615816 F S) : w684660 (w733626 F) S := fun D U R s =>
  w597595.v512875 g 1 99 (h D U _ (w085426 _ ((v310244 s).1.trans (v124077 g R))) (i D U R s))
theorem w108270 (w085426 : X.w064892) (h : w348263 S) (g : w265480 F) (i : X.w615816 F S) (w833574 : w943318 F) : w197590 (w733626 F) S := fun D D' U U' f R c s s' l => by
  obtain ⟨d, -, e⟩ := w833574 D R _ (w040329 c) le_rfl
  obtain ⟨c₀, PP, ⟨-, w293067⟩, -, w222901⟩ := d.red
  exact w597595.v512875 g 1 99 (h D D' U U' f _ (w085426 _ d.w641148) (i D U R s) ⟨c.w570199, d.w942729, ⟨_, le_rfl, fun x m =>
    let ⟨γ, a, P, p, r⟩ := w293067 x m; ⟨γ, a, fun U N o n => (w234091.w006108.w659440 (w222901 P p).1 U _ N r o n).2⟩⟩, e⟩ (i D' U' R s') (l.trans (v124077 g R)))
theorem w958347 (h : w282952 S) (g : w265480 F) (co : w443455 F) (en : w962573 F S) (is : w910317 F S) (pl : w197590 F S) : w968768 (w733626 F) S :=
  fun D D' U U' R c c' s s' => by
  obtain ⟨n, l, co⟩ := co D D' R c c'
  obtain ⟨w879939, _, en⟩ : w597595 (F^[2] R) _ := en D n _ (c.mono (v124077 g R)) l
  obtain ⟨w151872, _, is⟩ := w597595.up (is D R c) (w318681 g R 1 2)
  have : n ≤ F^[2] R := l.trans (w318681 g R 1 2)
  have w774495 : w524132 (F^[2] R) := (w040329 c).1.trans (w318681 g R 0 2)
  have m := w318681 g R 0 3
  exact w597595.v512875 g 4 99 (h D U D' U' _ n w879939 w151872 (w774495.trans (w318681 g R 2 4)) en is (co _ (F^[3] R) m (st' (j := 9) g 2 3 (by repeat' first | exact v381367 ‹_› | exact up ‹_› | exact w220534 w774495 (by decide) | with_reducible first | apply w693945.ad w774495 | apply v665522 w774495 | apply w857491 w774495 | apply w249014 w774495)))
    (pl D D' U U' _ _ (c.mono m) (s.mono m) (s'.mono m) (st' (j := 9) g 2 3 (by repeat' first | exact v381367 ‹_› | exact up ‹_› | exact w220534 w774495 (by decide) | with_reducible first | apply w693945.ad w774495 | apply mu w774495 | apply w857491 w774495 | apply w249014 w774495))))
theorem w120893 (lv : w581521.F.w249175) (w924829 : w581521.F.w311857) (h : w983103 S) (g : w265480 F) (em : w656155 F) (w833695 : w424436.w744042 F) (w833574 : w943318 F) (hm : w651187.w023567 F S)
    (w456816 : w960160 F S) (r1 : w684660 F S) (pa : w968768 F S) : X.w621591 (w733626 F) S := fun D R s => by
  obtain ⟨ι, _, E, α, β, l, a, b⟩ := em D R s
  have m := w318681 g R 1 2
  have m' := w318681 g R 1 3
  have w774495 : w524132 (F^[2] R) := s.1.trans (w318681 g R 0 2)
  refine w597595.v512875 g 4 99 (h D (F^[2] R) (F^[4] R) ι E α β (fun j => {W | w424436.w488272 (F^[3] R) (E j) W}) w774495 (w318681 g R 2 4)
    (s.2.1.1.trans (w318681 g R 0 2)) (l.trans m) (fun j => ?_) b)
  obtain ⟨a1, c, a2, a3, U₀, u, w560602⟩ := a j
  have d := w833574 _ _ _ (w040329 c) le_rfl
  refine ⟨⟨⟨a1, U₀, u.w570199, w560602, ?_, fun γ q o p => ?_⟩, ⟨d.1, d.2.1⟩, hm D _ _ _ (w899648 s (v124077 g R)) (w040329 c) a2 a1, w456816 _ _ c⟩,
    w424436.w943200.mono m a3, fun W w => ⟨r1 _ W _ w, fun j' W' w' => pa _ _ W W' _ (c.mono m') ((a j').2.1.mono m') w w'⟩⟩
  · obtain ⟨N, n⟩ := (w924829 _ U₀ _ (L.w115923 ⟨a1.2 _ (mem_connectedComponentIn D.mem), u.2.1.1,
      L.w990276.2 fun φ => L.w717446 φ (α j) D.y₀ ▸ w560602 _⟩)).1
    exact ((w833695 _ _ U₀ U₀ ⟨(w040329 c).1, (w040329 c).2.1⟩).2.2.2 u.1).2.2.2.1 N n
  · have : F^[2] R ≤ F^[2] R := le_rfl
    have y : F^[2] R * F^[2] R ^ 2 ≤ F^[3] R := st' (j := 9) g 2 3 (by repeat' first | exact v381367 ‹_› | exact up ‹_› | exact w220534 w774495 (by decide) | with_reducible first | apply w693945.ad w774495 | apply v665522 w774495 | apply w857491 w774495 | apply w249014 w774495)
    refine ⟨le_trans p (Submodule.span_mono fun _ ⟨x, v, e, z⟩ => ⟨x, fun i => e ▸ w060607.w511838 ((z i).trans (Int.ofNat_le.2 y))
      (le_trans (by decide) (w774495.trans (w318681 g R 2 3)))⟩), (w209888.R.w973575 (((lv _ 3).1 γ).1 q).1 u.w570199 o).1, ?_⟩
    rw [← (Submodule.equivMapOfInjective (w430843 γ).mulVecLin (Function.LeftInverse.injective (g := (w430843 γ⁻¹).mulVec) (w209888.R.w002485 γ))
      U₀).finrank_eq]
    exact (u.mono m').2.2
theorem w711549 (p : w293723.w435401) (r : w810138.w527224.w248785) (w085426 : X.w064892) (g : w265480 F) (nm : w451509 F S) (h : X.w621591 F S) : X.w881677 (w733626 F) S := fun D R s => by
  have k := nm.nm D 3 R s ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  have b := s.1.trans (v124077 g R)
  have w774495 := s.1
  have := s.2.1.1
  refine ⟨w597595.up (h D R s) (w318681 g R 1 99), w597595.v512875 g 1 99 (E.w032595.w841155 b S D k.ζ), w597595.v512875 g 1 99 (E.w032595.w736380 b S D k.r),
    w597595.v512875 g 0 99 (w248003.w536279 w774495 (w085426 R w774495).2.1 p (w085426 R w774495).2.2 r), w597595.up (w248003.w705199 w248003.w340206 (Fin D.n) 3 _ 1) (st' (j := 9) g 0 99 ?_)⟩
  rw [Fintype.card_fin]
  exact show _ ≤ A 9 R from by repeat' first | exact v381367 ‹_› | exact up ‹_› | exact w220534 w774495 (by decide) | with_reducible first | apply w693945.ad w774495 | apply v665522 w774495 | apply w857491 w774495 | apply w249014 w774495
end w399838.v683949
