module
public import P.M71284
public import P.M54255

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580
open w357961 w357961.w080701

abbrev w627510 (H N' : ℕ) : Finset v642603 := {v558972 H 0, v558972 N' 1, v558972 N' 2}

abbrev w647231 (H N' : ℕ) : Type := (m : w627510 H N') → Fin (w855532.size (m : v642603))

theorem w613107 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : w855532.size (v558972 q l) = q := by
  show (v558972 q l).1 + 2 = q
  simp only [v558972]
  omega

theorem w376963 (m : v642603) : 0 < w855532.size m := by
  show 0 < m.1 + 2
  omega

variable {H N' : ℕ}

theorem w686237 : v558972 H 0 ∈ w627510 H N' := Finset.mem_insert_self _ _

theorem w764351 : v558972 N' 1 ∈ w627510 H N' :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

theorem w324145 : v558972 N' 2 ∈ w627510 H N' :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

def w299036 (x : w647231 H N') : ℤ := ((x ⟨v558972 H 0, w686237⟩ : ℕ) : ℤ)

def w492915 (x : w647231 H N') : ℤ := ((x ⟨v558972 N' 1, w764351⟩ : ℕ) : ℤ)

def w556993 (x : w647231 H N') : ℤ := ((x ⟨v558972 N' 2, w324145⟩ : ℕ) : ℤ)

def w379500 (x : w647231 H N') : ℤ := w299036 x + (H : ℤ) * w492915 x

def w430884 (x : w647231 H N') : ℤ := w556993 x - w492915 x

def w158220 (v : ℤ) (x : w647231 H N') : ℤ := w379500 x + v * w430884 x

theorem w777384 (hH : 2 ≤ H) (x : w647231 H N') : 0 ≤ w299036 x ∧ w299036 x < H := by
  have h : ((x ⟨v558972 H 0, w686237⟩ : ℕ)) < H := lt_of_lt_of_eq (x ⟨v558972 H 0, w686237⟩).isLt (w613107 hH 0)
  unfold w299036
  omega

theorem w142634 (hN : 2 ≤ N') (x : w647231 H N') : 0 ≤ w492915 x ∧ w492915 x < N' := by
  have h : ((x ⟨v558972 N' 1, w764351⟩ : ℕ)) < N' := lt_of_lt_of_eq (x ⟨v558972 N' 1, w764351⟩).isLt (w613107 hN 1)
  unfold w492915
  omega

theorem w316403 (hN : 2 ≤ N') (x : w647231 H N') : 0 ≤ w556993 x ∧ w556993 x < N' := by
  have h : ((x ⟨v558972 N' 2, w324145⟩ : ℕ)) < N' := lt_of_lt_of_eq (x ⟨v558972 N' 2, w324145⟩).isLt (w613107 hN 2)
  unfold w556993
  omega

theorem w440214 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (o : w131897) : w136914 (v724479 q l) o = ((o (v558972 q l) : ℕ) : ℤ) := by
  unfold w136914 v724479
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_eq (o (v558972 q l)).isLt (w613107 hq l))]

theorem w850013 (hH : 2 ≤ H) (hN : 2 ≤ N') (o : w131897) : w258373 H N' o = w379500 (w886509 (w627510 H N') o) := by
  unfold w258373 w379500 w299036 w492915
  rw [w440214 hH, w440214 hN]
  rfl

theorem w613399 (hN : 2 ≤ N') (o : w131897) : w752671 N' o = w430884 (w886509 (w627510 H N') o) := by
  unfold w752671 w430884 w492915 w556993
  rw [w440214 hN, w440214 hN]
  rfl

def w912386 (H N' : ℕ) (r a a' : ℤ) : w647231 H N' := fun m =>
  ⟨((if (m : v642603) = v558972 H 0 then r else if (m : v642603) = v558972 N' 1 then a else a') %
      (w855532.size (m : v642603) : ℤ)).toNat, by
    have h1 := w376963 (m : v642603)
    have h2 := Int.emod_nonneg (if (m : v642603) = v558972 H 0 then r else if (m : v642603) = v558972 N' 1 then a else a')
      (show (w855532.size (m : v642603) : ℤ) ≠ 0 by omega)
    have h3 := Int.emod_lt_of_pos (if (m : v642603) = v558972 H 0 then r else if (m : v642603) = v558972 N' 1 then a else a')
      (show (0 : ℤ) < w855532.size (m : v642603) by omega)
    omega⟩

theorem w797079 {k s : ℕ} (h : k < s) : (((k : ℤ) % (s : ℤ)).toNat) = k := by
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  exact Int.toNat_natCast k

theorem w095531 (x : w647231 H N') : w912386 H N' (w299036 x) (w492915 x) (w556993 x) = x := by
  have w754179 : v558972 N' 1 ≠ v558972 H 0 := by
    intro h
    have h' := congrArg (fun n : v642603 => n.2) h
    simp only [v558972] at h'
    omega
  have w739633 : v558972 N' 2 ≠ v558972 H 0 := by
    intro h
    have h' := congrArg (fun n : v642603 => n.2) h
    simp only [v558972] at h'
    omega
  have h21 : v558972 N' 2 ≠ v558972 N' 1 := by
    intro h
    have h' := congrArg (fun n : v642603 => n.2) h
    simp only [v558972] at h'
    omega
  funext m
  obtain ⟨m, hm⟩ := m
  apply Fin.ext
  have hm' := hm
  simp only [w627510, Finset.mem_insert, Finset.mem_singleton] at hm'
  have hlt := (x ⟨m, hm⟩).isLt
  rcases hm' with rfl | rfl | rfl
  · dsimp only [w912386]
    rw [if_pos rfl]
    exact w797079 hlt
  · dsimp only [w912386]
    rw [if_neg w754179, if_pos rfl]
    exact w797079 hlt
  · dsimp only [w912386]
    rw [if_neg w739633, if_neg h21]
    exact w797079 hlt

theorem w400044 (hH : 2 ≤ H) (x : w647231 H N') :
    w912386 H N' (w379500 x % H) (w379500 x / H) (w379500 x / H + w430884 x) = x := by
  obtain ⟨h0, h1⟩ := w777384 hH x
  have w152520 : (H : ℤ) ≠ 0 := by omega
  have hr : w379500 x % H = w299036 x := by
    unfold w379500
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]
  have ha : w379500 x / H = w492915 x := by
    unfold w379500
    rw [Int.add_mul_ediv_left _ _ w152520, Int.ediv_eq_zero_of_lt h0 h1, zero_add]
  rw [hr, ha, show w492915 x + w430884 x = w556993 x by unfold w430884; ring]
  exact w095531 x

end w883580
