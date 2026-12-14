import P.M53164
import P.M05441
import P.M42519
import P.M32256
import P.M78924
import P.M71404
import P.M87990
import P.M49539

namespace w439130.w680124

open V.w618655 v518328 w705092 w494928 w402975

theorem w876769 {G : ℕ → ℕ} (h : w767388 G) : w855058 (w126701^[5] G) w382627 := by
  have t := w374723.w818269 (h.w812168 3) fun _ h' => w673938 _ _ ⟨h, h'⟩
  have w803773 : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[5] G = f (f (f^[3] G)) := fun _ => rfl
  rw [w803773]
  generalize w126701 (w126701^[3] G) = H at t
  have h₀ := t.good
  have e := w374723.w652370
  have p := Cone.w652370
  have w845117 := p.divisors p.present (e.w504398 t.w269525 t.w205107 t.w816557)
    (e.w614217 t.w205107 t.dual t.ext)
  have ul := h₀.w858901 0 fun _ h => e.w210231 t.conductor _ _ h (t.w727006.at h₀ 0) (t.generator.at h₀ 0)
  have w603763 := h₀.w858901 0 fun _ h => e.w146028 t.pole _ _ h (t.w727006.at h₀ 0) (t.generator.at h₀ 0)
  have w144888 := h₀.w858901 0 fun _ h => e.cut _ _ h (t.w727006.at h₀ 0)
  have cl := h₀.w858901 0 fun _ h => p.clear _ _ h
  have w517334 := h₀.w858901 1 fun _ h => p.w483221 p.present _ _ h (ul.at h₀ 1) (w603763.at h₀ 1)
    (e.w229215 t.pole _ (t.w464224.at h₀ 1)) (w144888.at h₀ 1)
  have ce := h₀.w858901 2 fun _ h => w653119 t.pole w845117 _ _ h (t.w727006.at h₀ 2) (w517334.at h₀ 2) (cl.at h₀ 2)
  exact (h₀.w858901 3 fun _ h => w268796 (w972321 t.pole) w884426 _ _ h (ce.at h₀ 3)).next h₀

theorem w422317 {m k : ℕ} (h : m ≤ k) (b : ℕ) : (ack m)^[5] b ≤ (ack k)^[5] b :=
  (ack_mono_right _).iterate_le_of_le (fun x => ack_mono_left x h) 5 b

theorem w412452 (k b : ℕ) : (ack k)^[5] b ≤ ack (k + 1) (b + 5) := Nat.add_comm 5 b ▸ w120644 k 5 b

theorem w747633 {m : ℕ} (hm : 16 ≤ m) : w032377 (w126701 (ack m)^[5]) :=
  w446546 (w660315 (m := 4) (by norm_num)) (w660315 (by omega))
    (fun b => (w069405 (fun _ => le_rfl) 9 b).trans (w422317 (by omega) b))
    (fun b => (w941856 b).trans (w422317 hm b)) w110700.1.2.1

theorem w414964 (mono : w504285) {m : ℕ} (hm : 16 ≤ m) : w855058 (w126701 (ack m)^[5])^[99 ^ 1] w175543 :=
  have k := w747633 hm
  have hK : w767388 (ack m)^[5] := w660315 (by omega)
  k.good.w858901 0 fun _ h => w066239 mono w019640 v420462 ⟨hK, hK.w111181 (i := 1) (by norm_num)⟩
    (w876769 (w660315 (m := 4) (by norm_num)) _ fun b =>
      (w069405 (fun _ => le_rfl) 5 b).trans (w422317 (by omega) b)) h (k.w342749 _ fun _ => le_rfl)

theorem w468199 {m : ℕ} (hm : 4 ≤ m) (b : ℕ) : w126701 (w126701 (ack m)^[5]) b ≤ ack (m + 3) (b + 5) :=
  (w258389 (by omega) (w258389 hm fun _ => le_rfl) b).trans (w412452 _ b)

theorem w660083 (mono : w504285) {m : ℕ} (hm : 16 ≤ m) : w175543 fun g => ack (m + 3) (g + 5) :=
  (w414964 mono hm).next (w747633 hm).good (by norm_num) _ (w468199 (by omega))

theorem w353519 (mono : w504285) {j m : ℕ} (hj : j ≤ m) (hm : 16 ≤ m) (levels : w057328 fun n => n * ack j (n + 1)) :
    (w900408 fun g => ack (m + 3) (g + 5)) ∧ (w659887 fun g => ack (m + 5) (g + 5)) ∧
      (w824234.w945519 → w872232 → w064727 fun g => ack (m + 5) (g + 5)) := by
  have k := w747633 hm
  have k' := w747633 (hm.trans m.le_succ)
  have hK : w767388 (ack m)^[5] := w660315 (by omega)
  have hK' : w767388 (ack (m + 1))^[5] := w660315 (by omega)
  have up : ∀ b, w126701 (ack m)^[5] b ≤ (ack (m + 1))^[5] b := w258389 (by omega) fun _ => le_rfl
  have small : ∀ b, ack j b ≤ w126701 (ack m)^[5] b := fun b => ((ack_mono_left b hj).trans
    (Function.id_le_iterate_of_id_le (fun x => (lt_ack_right m x).le) 4 _)).trans (hK.w464388 b)
  have top : ∀ b, w126701 (w126701 (w126701 (ack (m + 1))^[5])) b ≤ ack (m + 5) (b + 5) := fun b =>
    (w258389 (by omega) (w258389 (by omega) (w258389 (m := m + 1) (by omega) fun _ => le_rfl)) b).trans
      (w412452 _ b)
  have two := w468199 (m := m) (by omega)
  have le := w414964 mono hm
  have mid := hK'.w111181 (i := 2) (by norm_num)
  generalize w126701 (ack m)^[5] = G at *
  generalize (ack (m + 1))^[5] = K at *
  have hG := k.good
  have w379032 := hG.w858901 1 fun _ h => w592110 levels (fun n hn => Nat.mul_pos hn (ack_pos _ _))
    (fun n => hG.up (hG.v904578 (hG.w016201 2 n) ((small _).trans (hG.v073861 (i := 1)
      ((Nat.le_succ _).trans (hG.w188650 n))))) (by norm_num)) h (le.at hG 1)
  have lift : Lift (w126701 (w126701 K)) fun g => ack (m + 5) (g + 5) :=
    ⟨k'.good.w126701, fun b => (k'.good.w126701.w111181 (i := 1) (by norm_num) b).trans (top b)⟩
  have field := w379032 _ fun b => (hG.1.iterate_le_of_le up _ b).trans (mid b)
  exact ⟨w379032.next hG (by norm_num) _ two, w310231 k'.good k'.good.w464388 lift k'.w727006 k'.w691511 field,
    fun dual all => w813470 dual all k'.good k'.good.w464388 lift k'.w727006 k'.w691511 field⟩

end w439130.w680124
