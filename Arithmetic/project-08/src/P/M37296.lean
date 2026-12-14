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

private theorem w067338 {P : Type} (F : v412880 P) {κ : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (y : v879065 κ → P) {l : ℝ} (hy : ∀ i j, F.d (y (i, true, j)) (y (i, false, j)) = l) :
    2 * κ * (l * Real.log (Fintype.card Q)) ≤ F.val (w156992 (v094498 κ Q) y) := by
  have h : w356815 (w372561 (E := Fin 2 × Fin κ) (fun w b => ((w.1, !b, w.2) : v879065 κ)) fun _ => Q) (v094498 κ Q) :=
    w356815.sub' (fun e z => z (e.1, e.2.2)) fun z => by simp [w372561, v094498]
  refine le_trans (le_of_eq ?_) (F.v163401 h.v163401 y)
  simp [F.w372561, hy]

theorem w457423 (h : ¬ w026558) : ¬ w303269 w630478 := by
  rintro ⟨F, hF⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = 100 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, β = 12000 := ⟨_, rfl⟩
  have hκ' : (κ : ℝ) = 100 := by exact_mod_cast hκ
  have hβ' : (β : ℝ) = 12000 := by exact_mod_cast hβ
  obtain ⟨Λ, _, _, pos, hm, hpos, hlen, hdiam, w734129⟩ := w354128 κ
  have hnt : Nontrivial Λ := by
    refine ⟨hm (0, true, ⟨0, by omega⟩), hm (0, false, ⟨0, by omega⟩), fun e => ?_⟩
    have := hlen 0 ⟨0, by omega⟩
    rw [e, dist_self, hκ'] at this
    norm_num at this
  let G := F.tov412880.v663963 pos
  have hG : ∀ p q, G.d p q = dist (pos p) (pos q) := fun p q => by rw [v412880.w153851, F.w749239]
  set c : ℝ := 4 * κ + 8 + G.g (id : Λ → Λ) * Real.log #(univ : Finset Λ).offDiag with hc
  obtain ⟨u, ⟨L, J, w632629, w513829, w968821, hL⟩, hu, huc⟩ := ((w926859 h (δ := 1 / 100) (by norm_num) 1100).and
    ((eventually_ge_atTop 300).and (eventually_ge_atTop ⌈10 * c⌉₊))).exists
  replace huc : 10 * c ≤ u := Nat.ceil_le.1 huc
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  obtain ⟨H, w119855, hH⟩ := w361709 w632629 L w968821
  have w079641 := Real.log_two_gt_d9
  have w585468 := Real.log_two_lt_d9
  have hle := w410888.w549885 (β := β) hpos (by omega) w734129 hu w632629 w513829 w119855 hH hL (by rw [hκ', hβ']; linarith)
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Λ
  have w107972 := v412880.v974137.le' (F := G) (v412880.v974137.v663963 hF pos) (w727241.w857491 β)
    (w825182 (w502368 ⟨(p, q), by simp [hpq]⟩) β) hle id
  have hS := w067338 G (Q := Fin (2 ^ u)) hm fun i j => (hG _ _).trans (hlen i j)
  have hT := G.v212980 (E := (univ : Finset Λ).offDiag) (len := fun e => dist (pos e.1) (pos e.2)) u.cast_nonneg
    (L := 4 * κ + 8) (by positivity)
    fun e he => ⟨dist_pos.2 (hpos.ne (mem_offDiag.1 he).2.2), hdiam _ _, (hG _ _).le⟩
  rw [G.push', G.pow, Function.id_comp] at w107972
  rw [add_assoc, ← hc] at hT
  have hcard : Real.log (Fintype.card (Fin (2 ^ u))) = u * Real.log 2 := by simp
  rw [hcard, hκ'] at hS
  rw [hβ'] at w107972
  nlinarith

theorem w673479 (h : ¬ w026558) : ¬ w219943 w630478 := fun h' => w457423 h h'.w284285

theorem w091369 (h : ¬ w026558) : w499401 := w928156 (w673479 h)

theorem w761452 (h : ¬ w026558) : w159696 := w637297 (w673479 h)

end v816579

end w357961
