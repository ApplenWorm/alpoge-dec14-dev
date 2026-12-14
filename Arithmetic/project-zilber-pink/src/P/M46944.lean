import P.M89270
import P.M67623
import P.M61588
import P.M90223

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 80000
noncomputable section
namespace w581521.w926680.M
open Matrix w581521.L w581521.E.w590302 w399838 w399838.w930260
variable [Sc] {D : w063846}
omit [Sc] in
theorem w133489 {R : ℕ} (s : (w943200 D.L).p R) (i j k) : |D.L.c i j k| ≤ R := Int.natCast_natAbs _ ▸ Int.ofNat_le.2 (s.2 i j k)
theorem w345640 (h : w472791 D) :
    w930260.w213904 (w943200 D.L) 76 w943200 fun r : ℕ => ∃ _ : Fact r.Prime, 16 ≤ r ∧ ∃ Z, w561525 D (K := ℚ_[r]) Z ∧ ∀ i j, ‖Z i j‖ ≤ 1 := by
  have p := fun R => w399838.W.w184938 (D := D) (R := R) K.v783589.w303121 K.v783589.w180934 K.v783589.w761550 K.v783589.w397363 K.v783589.w085240
  refine w213904.w095575 (j := 74) ?_ fun R b s => p R b s.1 (w133489 s) h
  obtain ⟨H, e⟩ := (Set.finite_range fun p : _ × _ × _ => (D.L.c p.1 p.2.1 p.2.2).natAbs).bddAbove
  exact (p (65536 + D.n + H) (by unfold w399838.w524132; omega) (by omega)
    (w133489 ⟨show D.n ≤ _ by omega, fun i j k => le_add_left (e ⟨(i, j, k), rfl⟩)⟩) h).imp fun _ => And.right
theorem w304659 {n r R : ℕ} (a : n ≤ R) (b : r ≤ R) : w399838.W.w821038 n R + n * n + n.factorial * r ^ n ≤ w779882 99 R := by
  have x : ∀ {m}, m ≤ R → w488775 (w943200 R) (w943200 m) 0 := fun l => ⟨fun _ e => l.trans e⟩
  have p := fun {a b i j} x y => @w488775.add (w943200 R) i j a b _ x y
  have m := fun {a b i j} x y => @w488775.mul (w943200 R) i j a b _ x y
  have w := fun {a b i j} x y => @w488775.pow (w943200 R) i j a b _ x y
  have s := fun {a i} x => @w488775.v639272 (w943200 R) i a _ x
  have f := fun {a i} x => @w488775.v236714 (w943200 R) i a _ x
  have q := m (x a) (x a)
  have u := w (s (m (x a) (x le_rfl))) q
  exact le_trans ((p (p (m (f q) (w (s (m q (m u u))) q)) q) (m (f (x a)) (w (x b) (x a)))).le R le_rfl) (w894628 (by decide) le_rfl)
theorem w688866 {r : ℕ} [Fact r.Prime] {Z₀} (h₀ : w561525 D (K := ℚ_[r]) Z₀) (hz : ∀ i j, ‖Z₀ i j‖ ≤ 1) :
    w930260.w213904 ((w943200 D.L).v873474 (w943200 r)) 99 w943200 fun c : ℕ => ∀ D' ι (X : ℕ), W.w748115 D D' ι X X → ∃ (Z : _) (ν : w427199 D'.n ℚ_[r] → ℝ → Prop),
    w561525 D' (K := ℚ_[r]) Z ∧ ν 1 1 ∧ (∀ g a k b, ν g a → ν k b → ν (g * k) (a * b)) ∧
    (∀ i j, i ≠ j → ∀ t : ℚ_[r], ‖t‖ ≤ r → ν (w959722 D' (t • Z i j)) (2 ^ c)) ∧ ∀ g a, ν g a → ‖g‖ ≤ a * (X + 2) ^ c :=
  .v376620 (w804682 h₀) fun R s => (w399838.W.w804682 h₀ (w133489 s.1) hz).imp fun c h => ⟨h.1.trans (w304659 s.1.1 s.2), h.2⟩
end w581521.w926680.M
