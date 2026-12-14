import P.M90018

set_option autoImplicit false
noncomputable section
namespace w872523.P.v166931
open Matrix
open Fintype (card)

variable {Γ ι κ μ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

theorem w856003 (R : Type) [Ring R] : v930430 R (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem w282617 {L : w911996 Γ ι} {L' : w911996 Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ v930430 ℝ a * L.j = L'.j * v930430 ℝ a ∧ ∀ s ∈ Δ, v930430 w603599 a * L.ρ s = L'.ρ s * v930430 w603599 a := Iff.rfl

theorem v112434 {L : w911996 Γ ι} {L' : w911996 Γ κ} {L'' : w911996 Γ μ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ}
    {b : Matrix μ κ ℤ} (ha : a ∈ Hom L L' Δ) (hb : b ∈ Hom L' L'' Δ) : b * a ∈ Hom L L'' Δ := by
  rw [w282617] at ha hb ⊢
  refine ⟨?_, fun s hs => ?_⟩
  · rw [w099627, Matrix.mul_assoc, ha.1, ← Matrix.mul_assoc, hb.1, Matrix.mul_assoc]
  · rw [w099627, Matrix.mul_assoc, ha.2 s hs, ← Matrix.mul_assoc, hb.2 s hs, Matrix.mul_assoc]

theorem w400185 {L : w911996 Γ ι} {L' : w911996 Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} (ha : a ∈ Hom L L' ⊤) :
    a ∈ Hom L L' Δ := w282617.2 ⟨(w282617.1 ha).1, fun s _ => (w282617.1 ha).2 s (Subgroup.mem_top s)⟩

def w713764 (L : w911996 Γ ι) (Δ : Subgroup Γ) : Subring (Matrix ι ι ℤ) where
  carrier := {a | a ∈ Hom L L Δ}
  mul_mem' {a b} ha hb := v112434 (L := L) (L' := L) (L'' := L) hb ha
  one_mem' := w282617.2 ⟨by rw [w856003, Matrix.one_mul, Matrix.mul_one],
    fun s _ => by rw [w856003, Matrix.one_mul, Matrix.mul_one]⟩
  add_mem' ha hb := (Hom L L Δ).add_mem ha hb
  zero_mem' := (Hom L L Δ).zero_mem
  neg_mem' ha := (Hom L L Δ).neg_mem ha

theorem w385664 {L : w911996 Γ ι} {Δ : Subgroup Γ} {a : Matrix ι ι ℤ} : a ∈ w713764 L Δ ↔ a ∈ Hom L L Δ := Iff.rfl

theorem w920146 {X Y : ℕ} {S : Set (Matrix κ ι ℤ)} (h : v721114 X S) (hXY : X ≤ Y) : v721114 Y S := by
  unfold v721114 at h ⊢
  refine fun a ha => AddSubgroup.closure_mono (h := {b ∈ S | ∀ i j, |b i j| ≤ (X : ℤ)})
    (k := {b ∈ S | ∀ i j, |b i j| ≤ (Y : ℤ)}) ?_ (h ha)
  intro b hb
  exact ⟨hb.1, fun i j => (hb.2 i j).trans (by exact_mod_cast hXY)⟩

theorem w771436 {X Y : ℕ} {O : Subring (Matrix ι ι ℤ)} (h : Order X O) (hXY : X ≤ Y) : Order Y O := by
  obtain ⟨h1, r, b, h0, h2⟩ := h
  exact ⟨w920146 h1 hXY, r, b, h0, h2.trans (by exact_mod_cast hXY)⟩

theorem w176023 {R n : ℕ} (hR : w299695.w524132 R) (hn : n ≤ R) : (n + 1).factorial ≤ w299695.E 1 R :=
  w299695.w938564 hR ((w299695.Le.v576702 (w299695.Le.add (w299695.Le.v570375 (j := 0) hn) w299695.Le.v952775)).mono)

theorem v044035 (h1 : w733392) (h2 : w243231) (h3 : w883958) (h4 : w780492) (h5 : w771909) (w911673 : w181703) : w453838 := by
  intro Γ ι _ _ _ L R X χ Δ hR hn w920755 w491845
  obtain ⟨γ, L₁, E, w, hγ, hγ', hinv, hw⟩ := h3 Γ ι L χ w920755
  have hiso : w571054 L₁ L := ⟨rfl, γ.1, hγ, 1, one_pos, γ⁻¹.1, by rw [one_smul]; exact γ.inv_mul⟩
  obtain ⟨N, hN, hP⟩ := w491845 L₁ hiso
  have hadj := (h2 Γ ι L₁ χ E Δ hinv).1
  have hc : (0 : ℝ) < 1 / ((card ι + 1).factorial : ℝ) := one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))
  have hc' : (1 / ((card ι + 1).factorial : ℝ))⁻¹ ≤ (w299695.E 1 R : ℝ) := by
    rw [one_div, inv_inv]; exact Nat.cast_le.2 (w176023 hR hn)
  have hS := h4 ι (w299695.E 1 R) N (1 / ((card ι + 1).factorial : ℝ)) _ w (Hom L₁ L₁ Δ) (hR.E 1) (w299695.w718892 1 hn)
    hc hc' hw hadj hP
  rw [(w911673.2.1 12 R N hR).2.1] at hS
  have hO := h5 ι R _ _ (w713764 L₁ Δ) hR hn hinv.2.1.2 hadj hS
  refine ⟨γ, w713764 L₁ Δ, w771436 hO ?_, ?_, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · refine w911673.1 2 13 16 R _ X hR (by norm_num) (by norm_num) ?_
    unfold w857491
    exact Nat.pow_le_pow_left (by omega) _
  · intro m a hm ha
    exact (h1 Γ ι ι L₁ L₁).1 Δ m a hm ha
  · exact v112434 (w400185 hγ') (v112434 (w385664.1 ha) (w400185 hγ))
  · have h := v112434 (w400185 hγ) (v112434 ha (w400185 hγ'))
    rw [show γ⁻¹.1 * (γ.1 * a * γ⁻¹.1) * γ.1 = a by
      simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, Units.inv_mul_cancel_left]] at h
    exact w385664.2 h

end w872523.P.v166931

theorem w872523.P.v121985 (h1 : w872523.w733392) (h2 : w872523.w243231) (h3 : w872523.w883958) (h4 : w872523.w780492) (h5 : w872523.w771909) (w911673 : w872523.w181703) : w872523.w453838 :=
  w872523.P.v166931.v044035 h1 h2 h3 h4 h5 w911673
