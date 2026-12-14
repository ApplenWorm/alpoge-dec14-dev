module

public import P.M44935
public import P.M27731
public import P.M12252
public import P.M16933
import P.M40126

@[expose] public section

open Finset Filter Topology

namespace w357961

namespace v816579
open v810778 w080086

private theorem w067338 {P : Type} (F : v412880 P) {κ : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] (y : v879065 κ → P) {l : ℝ} (hy : ∀ i j, F.d (y (i, true, j)) (y (i, false, j)) = l) :
    2 * κ * (l * Real.log (Fintype.card Q)) ≤ F.val (w156992 (v094498 κ Q) y) := by
  have h := F.v163401 (w356815.sub'
    (S := w372561 (fun (e : Fin 2 × Fin κ) (b : Bool) => ((e.1, !b, e.2) : v879065 κ)) fun _ => Q)
    (T := v094498 κ Q) (fun v z => z (v.1, v.2.2))
    fun x => by simp [w372561, v094498, Prod.forall]).v163401 y
  rw [F.w372561] at h
  simpa [hy, Fintype.card_prod, mul_assoc] using h

theorem w457423 (h : ¬ w026558) : ¬ w303269 w630478 := by
  rintro ⟨F, hF⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = 100 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, β = 12000 := ⟨_, rfl⟩
  obtain ⟨Λ, _, _, pos, hm, hinj, hlen, hdiam, w734129⟩ := w354128 κ
  have w713276 : hm (0, true, ⟨0, by omega⟩) ≠ hm (0, false, ⟨0, by omega⟩) := fun he => by
    simpa [he, hκ] using hlen 0 ⟨0, by omega⟩
  haveI : Nontrivial Λ := ⟨⟨_, _, w713276⟩⟩
  set G := F.tov412880.v663963 pos
  have hd : ∀ p q, G.d p q = dist (pos p) (pos q) := fun p q => by simp [G, F.w749239]
  set c := 4 * (κ : ℝ) + 8 + G.g (id : Λ → Λ) * Real.log #(univ : Finset Λ).offDiag
  obtain ⟨u, ⟨L, J, w632629, w513829, hS, hL⟩, hu, hcu⟩ :=
    ((w926859 h (δ := 1 / 100) (by norm_num) 1100).and
      ((eventually_ge_atTop 300).and (eventually_ge_atTop ⌈10 * c⌉₊))).exists
  obtain ⟨H, w119855, hH⟩ := w361709 w632629 L hS
  have hT := w410888.w549885 (β := β) hinj (by omega) w734129 hu w632629 w513829 w119855 hH hL (by
    rw [hκ, hβ]; have := Real.log_two_lt_d9; push_cast; nlinarith)
  have hE : (univ : Finset Λ).offDiag.Nonempty := ⟨(_, _), by simpa using w713276⟩
  have key := v412880.v974137.le' (hF.v663963 pos) (w727241.w857491 β) (w825182 (w502368 hE) β)
    hT id
  rw [v412880.push', v412880.pow] at key
  have lo := w067338 G (Q := Fin (2 ^ u)) hm (l := κ) fun i j => by rw [hd, hlen]
  have hi := G.v212980 (E := (univ : Finset Λ).offDiag) (len := fun e => dist (pos e.1) (pos e.2))
    (ρ := u) u.cast_nonneg (L := 4 * κ + 8) (by positivity) fun e he =>
      ⟨dist_pos.2 (hinj.ne (mem_offDiag.1 he).2.2), hdiam _ _, (hd _ _).le⟩
  have hc : 10 * c ≤ u := (Nat.le_ceil _).trans (by exact_mod_cast hcu)
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    Function.id_comp] at lo key
  have := Real.log_two_gt_d9
  have w495827 : (κ : ℝ) = 100 := by exact_mod_cast hκ
  rw [w495827] at lo hi
  rw [show (β : ℝ) = 12000 by exact_mod_cast hβ] at key
  nlinarith

theorem w673479 (h : ¬ w026558) : ¬ w219943 w630478 := fun hn => w457423 h hn.w284285

theorem w091369 (h : ¬ w026558) : w499401 := w928156 (w673479 h)

theorem w761452 (h : ¬ w026558) : w159696 := w637297 (w673479 h)

end v816579

end w357961
