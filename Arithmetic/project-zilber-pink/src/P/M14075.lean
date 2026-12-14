import P.M34713
import P.M67588

set_option autoImplicit false
noncomputable section
namespace w399838.H.G
open w581521 w581521.H w581521.w399875 Matrix w399838.K
open w810138.w527224 (w488775)
variable {s : Sc} {i j n : ℕ} {D : w063846}
def w213904 (s : Sc) (j : ℕ) (P : ℕ → Prop) : Prop := ∃ c, w219439 s c j ∧ P c
def w146363 (D : w063846) := w693945.w236842 fun h : w191386 => h D
def w838500 (D : w063846) := w693945.w236842 fun h : w335065 => h D
def w691029 (D : w063846) := w693945.w236842 fun h : H.w660895 => h D
def w506854 (D : w063846) := w693945.w236842 fun h : w368684 => h D
def w533028 (D : w063846) := w693945.w236842 fun h : w811967 => h D
def w753260 (n : ℕ) := w693945.w236842 fun h : w810138.w527224.w699476 => h (Fin n × Fin n)
theorem w153357 (s : Sc) (K : ℝ) (a k : ℕ) [h : w219439 s (a + k) i] (e : K ≤ a := by push_cast; rfl) :
    w213904 s i fun c => ∀ B : ℝ, 2 ≤ B → K * B ^ k ≤ B ^ c := ⟨_, h, v185148 e k⟩
structure Z (s : Sc) (D : w063846) : Prop extends w094225 D s.R where
  w595371 : w488775 s.R (w825663 D.L ℝ) ∧ w488775 s.R (w825663 D.L ℝ)⁻¹
  w484959 : w488775 s.R (w825663 D.L ℂ) ∧ w488775 s.R (w825663 D.L ℂ)⁻¹
  w : w488775 s.R (w678029 ((w825663 D.L ℤ).det • (w825663 D.L ℤ).adjugate))
  dt : w219439 s (w825663 D.L ℤ).det.natAbs 0
theorem Z.o153732 (z : Z s D) : w219439 s D.n 0 := ⟨z.sz.1⟩
theorem w823203 {a b c : ℕ} (p : a ≤ s.v836415 j) (q : b ≤ s.v836415 j) (r : c ≤ s.v836415 j) : a + (b + c) ≤ s.v836415 (j + 1) :=
  le_trans (by omega) (o097893 s (3 * s.v836415 j) _)
section
variable {X K : Type} [NormedField K] {w : X → ℝ → Prop} {m : X → ℝ} {M M' : X → w427199 n K}
variable (s w m) in
def w622715 (j : ℕ) (M : X → w427199 n K) : Prop := w641763 w m (s.v836415 j) M
theorem w622715.up (h : w622715 s w m i M) (j : ℕ) (l : i ≤ j := by omega) : w622715 s w m j M := w641763.up h (s.up l)
theorem w622715.v153197 [w219439 s n 0] (h : w622715 s w 1 i M) (k : w622715 s w m j M') : w622715 s w m (max i j + 1) fun x => M x * M' x :=
  (w641763.v153197 h k).up (w823203 (o097893 s n _) s.up s.up)
theorem w622715.r [w219439 s n 0] (h : w622715 s w m i M) (k : w622715 s w 1 j M') : w622715 s w m (max i j + 1) fun x => M x * M' x :=
  (w641763.r h k).up (w823203 (o097893 s n _) s.up s.up)
theorem w622715.add (h : w622715 s w m i M) (k : w622715 s w m j M') : w622715 s w m (max i j + 1) fun x => M x + M' x :=
  (w641763.add h k).up (w823203 (o097893 s 2 _) s.up s.up)
theorem w622715.v121055 (h : w622715 s w m i M) (k : w622715 s w m j M') : w622715 s w m (max i j + 1) fun x => M x - M' x :=
  (w641763.v121055 h k).up (w823203 (o097893 s 2 _) s.up s.up)
theorem w622715.v480196 (h : w622715 s w m i M) : w622715 s w m i fun x => -M x := w641763.v480196 h
theorem w622715.v159054 (h : w622715 s w m i M) : w622715 s w m i fun x => (M x)ᵀ := w641763.v159054 h
theorem w622715.smul (h : w622715 s w m i M) (r : K) (e : ‖r‖ ≤ (2 : ℕ) := by norm_num) : w622715 s w m (i + 1) fun x => r • M x :=
  (w641763.smul r e h).up (o097893 s _ _)
theorem w622715.const {C : w427199 n K} (h : w488775 s.R C) : w622715 s w 1 0 fun _ => C := w641763.const h
theorem w622715.v122109 : w622715 s w 1 0 fun _ => (1 : w427199 n K) := w641763.v122109.up (Nat.zero_le _)
theorem w622715.v910903 (h : ∀ x B, w x B → w488775 B (M x)) : w622715 s w 1 0 M := (w641763.v910903 h).up (o097893 s 1 _)
theorem w622715.wt (h : ∀ x B, w x B → w488775 (m x) (M x)) : w622715 s w m 0 M := (w641763.wt h).up (Nat.zero_le _)
theorem w622715.v179057 (z : Z s D) {v : X → w295602 D.n K} (h : ∀ x B, 2 ≤ B → w x B → ‖v x‖ ≤ s.R ∨ ‖v x‖ ≤ B) :
    w622715 s w 1 3 fun x => ad D.L K (v x) :=
  have := z.o153732
  have r : (1 : ℝ) ≤ s.R := Nat.one_le_cast.2 (o097893 s 1 0)
  (w641763.v179057 z.sz s.R fun x B b p => (h x B b p).elim (·.trans (by nlinarith)) (·.trans (by nlinarith))).up
    (o097893 s (D.n * (s.v836415 0 * s.v836415 0) + 1) 3)
end
end w399838.H.G
