module

public import P.M58773
public import P.M92676

@[expose] public section

namespace w357961.v810778.w383403
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.v509967

lemma w970593 {T s : ℕ} {ι B : Type} [Fintype B] {p : (v188849 T → ι ⊕ B → F) → Prop} {q : (v188849 T → ι → F) → Prop}
    (h : w851932 s fun x => v777704 (p x)) (f : (v188849 T → ι → F) → v188849 T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : w851932 (card B + s) fun x => v777704 (q x) :=
  w322627 (w256543 h) le_rfl fun x => (v810778.w285766.w963056 _ (e x)).symm

lemma w183562 {T s a : ℕ} {ι κ A : Type} [Fintype A] {f : (v188849 T → ι → F) → w654877} {g : (v188849 T → κ → F) → w654877}
    {P : (v188849 T → ι → F) → Prop} (U : (v188849 T → ι → F) → v188849 T → A → F) (hA : card A ≤ a)
    (hL : w152878 s 0 fun x : v188849 T → ι ⊕ A → F =>
      v777704 (P (fun h i => x h (.inl i)) ∧ (fun h i => x h (.inr i)) = U fun h i => x h (.inl i)))
    (r : (ι ⊕ A → F) → κ → F) (hr : ∀ k, w843220 (r · k)) (e : ∀ x, P x → f x = g fun h => r (Sum.elim (x h) (U x h))) :
    w777142 s 0 a (fun x => v777704 (P x) * f x) g := by
  refine ⟨A, inferInstance, _, r, hA, hL, fun _ => w849728.v777704 _, hr, fun x => ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, w935483, mul_assoc, ← mul_sum]
  rw [w967944 (U x) fun u => g fun h => r (Sum.elim (x h) (u h))]
  by_cases h : P x
  · rw [e x h]
  · rw [w689352 h, zero_mul, zero_mul]

lemma w423252 {c d j W a t k T P q n : ℕ} (hq : q ≤ W) (hn : n ≤ c * (j + 1) * P * a) (hT : T ≤ a * (t + 1))
    (a0 : 0 < a) (P0 : 0 < P) :
    q * (1 + n * (2 + t)) + (q * (c * (j + 1) ^ 2 * P * a * (t + k + 1)) +
      d * (j + 1) ^ 4 * W * (n * (2 + t) + T + 1)) ≤
      (d + 1) * (3 * c + 2) * (j + 1) ^ 5 * P * W * a * (t + k + 1) := by
  obtain ⟨u, hu⟩ : ∃ u, u = P * a * (t + k + 1) := ⟨_, rfl⟩
  have u1 : a * (t + 1) ≤ u := by
    rw [hu, mul_assoc]; exact le_trans (by gcongr; omega) (Nat.le_mul_of_pos_left _ P0)
  have u0 : 0 < a * (t + 1) := by positivity
  have h1 : n * (2 + t) ≤ 2 * c * (j + 1) * u :=
    (Nat.mul_le_mul hn (show 2 + t ≤ 2 * (t + k + 1) by omega)).trans_eq (by rw [hu]; ring)
  have h2 : u ≤ (j + 1) * u := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : n * (2 + t) + T + 1 ≤ (2 * c + 2) * ((j + 1) * u) := by linarith
  have w182631 : ∀ e ≤ 4, (j + 1) ^ e ≤ (j + 1) ^ 4 := fun e h => Nat.pow_le_pow_right (by omega) h
  have h4 : q * (1 + n * (2 + t)) ≤ W * ((j + 1) ^ 4 * ((2 * c + 2) * ((j + 1) * u))) :=
    Nat.mul_le_mul hq (le_trans (by omega) (h3.trans (Nat.le_mul_of_pos_left _ (by positivity))))
  have h5 : q * (c * (j + 1) ^ 2 * P * a * (t + k + 1)) ≤ W * (c * ((j + 1) ^ 4 * ((j + 1) * u))) :=
    Nat.mul_le_mul hq (le_trans (le_of_eq (by rw [hu]; ring))
      (Nat.mul_le_mul_left c (Nat.mul_le_mul_right ((j + 1) * u) (w182631 1 (by omega)))))
  have w911673 := Nat.mul_le_mul_left (d * (j + 1) ^ 4 * W) h3
  rw [show (d + 1) * (3 * c + 2) * (j + 1) ^ 5 * P * W * a * (t + k + 1) =
    (d + 1) * (3 * c + 2) * (W * ((j + 1) ^ 4 * ((j + 1) * u))) by rw [hu]; ring]
  have : 0 ≤ d * c * (W * ((j + 1) ^ 4 * ((j + 1) * u))) := Nat.zero_le _
  linarith

lemma w278476 : ∃ c, ∀ (T W a j k κ : ℕ) (Q J w613442 Kv : Type) [Fintype Q] [Fintype J] [Fintype w613442] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T →
    T ≤ a * (card w613442 + card Kv + 1) →
    ∃ (Q₁ J₁ : Type) (_ : Fintype Q₁) (_ : Fintype J₁) (w767388 : (v188849 T × Q × J → F) → Prop)
      (Z : (v188849 T → Q × J × w870640 w613442 Kv → F) → v188849 T → Q₁ × J₁ × w870640 w613442 Kv → F),
      2 ^ κ * card Q₁ ≤ c * (j + 1) ^ 3 * W ∧ card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → w767388 S) ∧
      (∀ x, w767388 (fun p => x p.1 (p.2.1, p.2.2, v089970)) → w034797 (Z x) =
        ∏ g, ∏ q, if w263970 a κ (wt fun i => x g (q, i, v089970)) then w682678 fun p => x g (q, p) else 1) ∧
      w851932 (c * (j + 1) ^ 5 * 2 ^ j * W * a * (card w613442 + card Kv + k + 1))
        fun x : v188849 T → Q × J × w870640 w613442 Kv ⊕ Q₁ × J₁ × w870640 w613442 Kv → F =>
          v777704 (w767388 (fun p => x p.1 (.inl (p.2.1, p.2.2, v089970))) ∧
            (fun g p => x g (.inr p)) = Z fun g p => x g (.inl p)) := by
  obtain ⟨c, H⟩ := w951140
  obtain ⟨d, D⟩ := w808868
  refine ⟨(d + 1) * (3 * c + 2), fun T W a j k κ Q J w613442 Kv _ _ _ _ hQ w513829 hk a0 hκ hW hW' hT => ?_⟩
  obtain ⟨J₁, _, Y, w223984, y2, w501625⟩ := H a j k κ J w613442 Kv w513829 hk a0 hκ
  obtain ⟨Q₁, _, w161820, ν, d1, d2, d3, w485701⟩ := D T W j κ Q (J₁ × w870640 w613442 Kv) hQ hκ hW hW'
  let fl : (v188849 T × Q × J → F) → v188849 T × Q → F := fun S p => v777704 (w263970 a κ (wt fun i => S (p.1, p.2, i)))
  let fx : (v188849 T → Q × J × w870640 w613442 Kv → F) → v188849 T × Q → F := fun x => fl fun p => x p.1 (p.2.1, p.2.2, v089970)
  refine ⟨Q₁, J₁, inferInstance, inferInstance, fun S => w161820 (fl S),
    fun x g p => w043798 (fx x) (ν (fx x)) (fun r => Y (fun s => x r.1 (r.2, s)) p.2) (g, p.1),
    d1.trans (by gcongr; nlinarith), w223984.trans (by gcongr; nlinarith), fun S h => d2 _ ?_, fun x h => ?_, ?_⟩
  · rw [mul_assoc] at h ⊢
    exact w127860 a0 (by simpa [mul_comm] using hQ) S h
  · rw [w034797, ← Fintype.prod_prod_type', ← Fintype.prod_prod_type']
    refine (w266221 (d3 _ h) (fun r => Y fun s => x r.1 (r.2, s)) w682678 (w537436 fun _ => zero_ne_one)).trans
      (prod_congr rfl fun r _ => ?_)
    by_cases q : w263970 a κ (wt fun i => x r.1 (r.2, i, v089970))
    · rw [ite_eq_left q, ite_eq_left (w147641 q), y2 _ q]
    · rw [ite_eq_right q, ite_eq_right fun o => q (w831236.1 o)]
  refine v708981.mono (w970593 (B := Q × (Unit ⊕ J₁ × w870640 w613442 Kv)) (w322627 (w203413 (v708981.loc (w624417 fun q : Q =>
    w609473 w501625 (Sum.elim (fun s => .inl (.inl (q, s))) fun s => .inr (q, s))))
    (w673907 (f := fun x => Sum.elim (fun q => x (.inr (q, .inl ()))) fun p =>
      p.1.elim (fun q => x (.inr (q, .inr p.2))) fun q => x (.inl (.inr (q, p.2)))) w485701 ?_)) le_rfl
      fun x => by rw [w781523, w123454])
    (fun x g p => Sum.elim (fun _ => fx (fun g s => x g (.inl s)) (g, p.1)) (Y fun s => x g (.inl (p.1, s))) p.2)
    fun x b => ?_) ?_
  · rintro (q | ⟨q | q, p⟩) <;> exact .v910903 _
  · simp only [Sum.elim_inl, Sum.elim_inr]
    refine (and_congr_left' ⟨fun h => funext₂ fun g p => congrFun (h g p.1) p.2, fun h g q => h ▸ rfl⟩).trans
      (and_congr_right ?_)
    rintro rfl
    exact and_congr_right' ⟨fun h => funext₂ fun g p => h g p.1 p.2, fun h g q p => congrFun₂ h g (q, p)⟩
  · have e : card (w870640 w613442 Kv) = 2 + (card w613442 + card Kv) := by simp [add_assoc]
    simp only [Fintype.card_prod, e, Fintype.card_sum (α := Unit),           Fintype.card_unit]
    exact w423252 hQ (w223984.trans (by gcongr)) hT a0 (Nat.two_pow_pos      j)

end
end w357961.v810778.w383403
