module

public import P.M04735
public import P.M74183

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580
namespace w196986
open w357961 w357961.w080701 MeasureTheory

variable (P Ω : ℕ) {q D : ℕ}

def w127347 (a : ZMod q) : ℕ := a.val % Ω / P

def w881407 (a : ZMod q) (b : ZMod D) : ZMod q := a - ((P * b.val : ℕ) : ZMod q)

def w328316 (a : ZMod q) (b : ZMod D) : ZMod D := b - ((w127347 P Ω a : ℕ) : ZMod D)

def v382616 (a : ZMod q) (b : ZMod D) : ℕ := P * (w328316 P Ω a b).val / Ω

def w525656 (a : ZMod q) (b : ZMod D) : ZMod D := b + ((w127347 P Ω (w881407 P a b) : ℕ) : ZMod D)

def w767388 (a : ZMod q) (b : ZMod D) : Prop :=
  P * b.val ≤ a.val ∧ w127347 P Ω a ≤ b.val ∧ P ≤ P * (w328316 P Ω a b).val % Ω ∧
    b.val + w127347 P Ω (w881407 P a b) < D

def v776099 (c : ZMod q × ℕ) : ZMod P × ℕ × ZMod D :=
  ((c.1.val : ZMod P), c.1.val / Ω - 1 - c.2,
    (((c.1.val - (c.1.val / Ω - 1 - c.2) * Ω) / P : ℕ) : ZMod D))

def v037707 (c : ZMod P × ℕ × ZMod D) : ℕ :=
  c.2.1 * Ω + (c.1 - ((c.2.1 * Ω : ℕ) : ZMod P)).val + P * c.2.2.val

def v570701 (c : ZMod P × ℕ × ZMod D) : ZMod q × ℕ :=
  ((v037707 P Ω c : ZMod q), v037707 P Ω c / Ω - 1 - c.2.1)

theorem w315520 {n y : ℕ} (hP : 0 < P) (w976298 : 0 < Ω) (ha : P * y ≤ n) (hb : n % Ω / P ≤ y)
    (hd : P ≤ P * (y - n % Ω / P) % Ω) :
    (n - P * y) / Ω = n / Ω - 1 - P * (y - n % Ω / P) / Ω ∧ P * (y - n % Ω / P) / Ω + 1 ≤ n / Ω := by
  have w459039 := Nat.div_add_mod n Ω
  have w367924 := Nat.div_add_mod (n % Ω) P
  have w931733 : n % Ω % P < P := Nat.mod_lt _ hP
  have w255218 := Nat.div_add_mod (P * (y - n % Ω / P)) Ω
  have w590838 : P * (y - n % Ω / P) % Ω < Ω := Nat.mod_lt _ w976298
  have w710869 : P * (y - n % Ω / P) + P * (n % Ω / P) = P * y := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hb]
  have hCA : Ω * (P * (y - n % Ω / P) / Ω) < Ω * (n / Ω) := by omega
  have w658184 := Nat.lt_of_mul_lt_mul_left hCA
  refine ⟨?_, by omega⟩
  obtain ⟨V, hV⟩ : ∃ V, V = n / Ω - 1 - P * (y - n % Ω / P) / Ω := ⟨_, rfl⟩
  have hA : n / Ω = V + P * (y - n % Ω / P) / Ω + 1 := by omega
  have w920223 : Ω * (n / Ω) = Ω * V + Ω * (P * (y - n % Ω / P) / Ω) + Ω := by rw [hA]; ring
  rw [← hV]
  have h1 : (n - P * y - Ω * V) + Ω * V = n - P * y := by omega
  have h2 : n - P * y - Ω * V < Ω := by omega
  exact ((Nat.div_mod_unique w976298).2 ⟨h1, h2⟩).1

theorem w390191 [NeZero q] [NeZero D] (hP : 0 < P) (w976298 : 0 < Ω) {a : ZMod q} {b : ZMod D}
    (h : w767388 P Ω a b) :
    v776099 P Ω (a, v382616 P Ω a b) = (((w881407 P a b).val : ZMod P), (w881407 P a b).val / Ω, w525656 P Ω a b) ∧
      v570701 P Ω (((w881407 P a b).val : ZMod P), (w881407 P a b).val / Ω, w525656 P Ω a b) = (a, v382616 P Ω a b) := by
  obtain ⟨ha, hb, hd, hc⟩ := h
  have hb' : a.val % Ω / P ≤ b.val := hb
  have hx : (w881407 P a b).val = a.val - P * b.val := by
    have h1 : w881407 P a b = ((a.val - P * b.val : ℕ) : ZMod q) := by
      unfold w881407
      rw [Nat.cast_sub ha, ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt a))]
  have w500833 : (w328316 P Ω a b).val = b.val - a.val % Ω / P := by
    have h1 : w328316 P Ω a b = ((b.val - a.val % Ω / P : ℕ) : ZMod D) := by
      unfold w328316 w127347
      rw [Nat.cast_sub hb', ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt b))]
  have hs : w127347 P Ω (w881407 P a b) = (a.val - P * b.val) % Ω / P := by
    unfold w127347
    rw [hx]
  have hny : (w525656 P Ω a b).val = b.val + (a.val - P * b.val) % Ω / P := by
    have hc' : b.val + (a.val - P * b.val) % Ω / P < D := by rw [← hs]; exact hc
    have h1 : w525656 P Ω a b = ((b.val + (a.val - P * b.val) % Ω / P : ℕ) : ZMod D) := by
      unfold w525656
      rw [hs, Nat.cast_add, ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt hc']
  have hcell : v382616 P Ω a b = P * (b.val - a.val % Ω / P) / Ω := by
    unfold v382616
    rw [w500833]
  have hd' : P ≤ P * (b.val - a.val % Ω / P) % Ω := by rw [← w500833]; exact hd
  obtain ⟨hV, hCA⟩ := w315520 P Ω hP w976298 ha hb' hd'
  rw [hcell]
  rw [hx]
  generalize hxv : a.val - P * b.val = w139685 at hV hny hs
  have w261240 : a.val = w139685 + P * b.val := by omega
  have w961996 := Nat.div_add_mod w139685 Ω
  have w186441 := Nat.div_add_mod (w139685 % Ω) P
  have w933254 : w139685 % Ω % P < P := Nat.mod_lt _ hP
  generalize hC : P * (b.val - a.val % Ω / P) / Ω = C at hV hCA
  refine ⟨?_, ?_⟩
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show ((a.val : ℕ) : ZMod P) = ((w139685 : ℕ) : ZMod P)
      rw [w261240, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    · show a.val / Ω - 1 - C = w139685 / Ω
      exact hV.symm
    · show (((a.val - (a.val / Ω - 1 - C) * Ω) / P : ℕ) : ZMod D) = w525656 P Ω a b
      have w745083 : a.val - w139685 / Ω * Ω = w139685 % Ω % P + P * (w139685 % Ω / P + b.val) := by
        have hmul : P * (w139685 % Ω / P + b.val) = P * (w139685 % Ω / P) + P * b.val := Nat.mul_add _ _ _
        have hcomm : w139685 / Ω * Ω = Ω * (w139685 / Ω) := Nat.mul_comm _ _
        omega
      rw [← hV, w745083, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt w933254, Nat.zero_add]
      unfold w525656
      rw [hs, Nat.cast_add, ZMod.natCast_zmod_val, add_comm]
  · have hsub : w139685 - w139685 / Ω * Ω = w139685 % Ω := by
      have hcomm : w139685 / Ω * Ω = Ω * (w139685 / Ω) := Nat.mul_comm _ _
      omega
    have hle : w139685 / Ω * Ω ≤ w139685 := Nat.div_mul_le_self w139685 Ω
    have hw : (((w139685 : ℕ) : ZMod P) - ((w139685 / Ω * Ω : ℕ) : ZMod P)).val = w139685 % Ω % P := by
      rw [← Nat.cast_sub hle, hsub, ZMod.val_natCast]
    have w266882 : v037707 P Ω (((w139685 : ℕ) : ZMod P), w139685 / Ω, w525656 P Ω a b) = a.val := by
      unfold v037707
      simp only
      rw [hw, hny]
      have hmul : P * (b.val + w139685 % Ω / P) = P * b.val + P * (w139685 % Ω / P) := Nat.mul_add _ _ _
      have hcomm : w139685 / Ω * Ω = Ω * (w139685 / Ω) := Nat.mul_comm _ _
      omega
    unfold v570701
    rw [w266882, ZMod.natCast_zmod_val]
    refine Prod.ext rfl ?_
    show a.val / Ω - 1 - w139685 / Ω = C
    omega

theorem w775159 {A B : w131897 → Prop} (h : ∀ ω, A ω → B ω) : v780494 A ≤ v780494 B := by
  unfold v780494
  exact measureReal_mono (fun ω hω => h ω hω)

theorem w278166 (A B : w131897 → Prop) : v780494 (fun ω => A ω ∨ B ω) ≤ v780494 A + v780494 B := by
  unfold v780494
  rw [Set.setOf_or]
  exact measureReal_union_le _ _

theorem w645179 {Γ : Type} [Fintype Γ] {E : w131897 → Γ} (hE : w369767 E) (p : Γ → Prop) (N : ℕ)
    (h : ∀ [DecidablePred p], (Finset.univ.filter p).card ≤ N) :
    v780494 (fun ω => p (E ω)) ≤ (N : ℝ) / Fintype.card Γ := by
  classical
  rw [w063112.w134808 hE p]
  unfold w932335.v780494
  gcongr
  exact_mod_cast (@h _)

end w196986
end w883580
