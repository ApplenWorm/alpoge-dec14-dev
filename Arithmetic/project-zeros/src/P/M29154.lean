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
  w322627 (w256543 h) le_rfl fun x => (w285766.w963056 (f x) (e x)).symm

lemma w183562 {T s a : ℕ} {ι κ A : Type} [Fintype A] {f : (v188849 T → ι → F) → w654877} {g : (v188849 T → κ → F) → w654877}
    {P : (v188849 T → ι → F) → Prop} (U : (v188849 T → ι → F) → v188849 T → A → F) (hA : card A ≤ a)
    (hL : w152878 s 0 fun x : v188849 T → ι ⊕ A → F =>
      v777704 (P (fun h i => x h (.inl i)) ∧ (fun h i => x h (.inr i)) = U fun h i => x h (.inl i)))
    (r : (ι ⊕ A → F) → κ → F) (hr : ∀ k, w843220 (r · k)) (e : ∀ x, P x → f x = g fun h => r (Sum.elim (x h) (U x h))) :
    w777142 s 0 a (fun x => v777704 (P x) * f x) g := by
  refine ⟨A, inferInstance, _, r, hA, hL, fun x => w849728.v777704 _, hr, fun x => ?_⟩
  show v777704 (P x) * f x = ∑ u, v777704 (P x ∧ u = U x) * g fun h => r (Sum.elim (x h) (u h))
  by_cases hP : P x
  · simp only [hP, true_and, w967944]
    simp [v777704, e x hP]
  · simp [hP, v777704]

lemma w423252 {c d j W a t k T P q n : ℕ} (hq : q ≤ W) (hn : n ≤ c * (j + 1) * P * a) (hT : T ≤ a * (t + 1))
    (a0 : 0 < a) (P0 : 0 < P) :
    q * (1 + n * (2 + t)) + (q * (c * (j + 1) ^ 2 * P * a * (t + k + 1)) +
      d * (j + 1) ^ 4 * W * (n * (2 + t) + T + 1)) ≤
      (d + 1) * (3 * c + 2) * (j + 1) ^ 5 * P * W * a * (t + k + 1) := by
  set L := j + 1 with hL
  set u := P * a * (t + k + 1) with hu
  have L1 : 1 ≤ L := by omega
  have u1 : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hn' : n * (2 + t) ≤ 2 * c * L * u := by
    calc n * (2 + t) ≤ c * L * P * a * (2 * (t + k + 1)) := Nat.mul_le_mul hn (by omega)
      _ = 2 * c * L * u := by rw [hu]; ring
  have hT' : T ≤ L * u := by
    calc T ≤ a * (t + 1) := hT
      _ ≤ 1 * (P * a * (t + k + 1)) := by
        rw [one_mul, mul_assoc]; exact Nat.le_mul_of_pos_left _ P0 |>.trans' (Nat.mul_le_mul_left _ (by omega))
      _ ≤ L * u := Nat.mul_le_mul_right _ L1
  have hs : n * (2 + t) + T + 1 ≤ (2 * c + 2) * L * u := by nlinarith
  have w311857 : L ≤ L ^ 5 := Nat.le_self_pow (by norm_num) _
  have L2 : L ^ 2 ≤ L ^ 5 := Nat.pow_le_pow_right L1 (by norm_num)
  have e1 : q * (1 + n * (2 + t)) ≤ W * ((1 + 2 * c) * L ^ 5 * u) := by
    apply Nat.mul_le_mul hq
    nlinarith [Nat.mul_le_mul_left (2 * c) (Nat.mul_le_mul w311857 (le_refl u))]
  have e2 : q * (c * L ^ 2 * P * a * (t + k + 1)) ≤ W * (c * L ^ 5 * u) := by
    apply Nat.mul_le_mul hq
    rw [hu]; have := Nat.mul_le_mul_left c L2
    calc c * L ^ 2 * P * a * (t + k + 1) = c * L ^ 2 * (P * a * (t + k + 1)) := by ring
      _ ≤ c * L ^ 5 * (P * a * (t + k + 1)) := Nat.mul_le_mul_right _ this
  have w694113 : d * L ^ 4 * W * (n * (2 + t) + T + 1) ≤ W * (d * (2 * c + 2) * L ^ 5 * u) := by
    calc d * L ^ 4 * W * (n * (2 + t) + T + 1) ≤ d * L ^ 4 * W * ((2 * c + 2) * L * u) := Nat.mul_le_mul_left _ hs
      _ = W * (d * (2 * c + 2) * L ^ 5 * u) := by ring
  calc _ ≤ W * ((1 + 2 * c) * L ^ 5 * u) + (W * (c * L ^ 5 * u) + W * (d * (2 * c + 2) * L ^ 5 * u)) :=
        Nat.add_le_add e1 (Nat.add_le_add e2 w694113)
    _ = ((1 + 3 * c) + d * (2 * c + 2)) * (L ^ 5 * W * u) := by ring
    _ ≤ (d + 1) * (3 * c + 2) * (L ^ 5 * W * u) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by rw [hu]; ring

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
  obtain ⟨c, hc⟩ := w951140
  obtain ⟨d, hd⟩ := w808868
  refine ⟨(d + 1) * (3 * c + 2), fun T W a j k κ Q J w613442 Kv _ _ _ _ hQ w513829 hak a0 hκ w537358 w390048 hT => ?_⟩
  obtain ⟨J₁, _, Y, w223984, y2, w501625⟩ := hc a j k κ J w613442 Kv w513829 hak a0 hκ
  obtain ⟨Q₁, _, w161820, ν, d1, d2, d3, w485701⟩ := hd T W j κ Q (J₁ × w870640 w613442 Kv) hQ hκ w537358 w390048
  have cd : c ≤ (d + 1) * (3 * c + 2) := by nlinarith
  have w396367 : d ≤ (d + 1) * (3 * c + 2) := by nlinarith
  let fl : (v188849 T → Q × J × w870640 w613442 Kv → F) → v188849 T × Q → F :=
    fun x p => v777704 (w263970 a κ (wt fun i => x p.1 (p.2, i, v089970)))
  let Z : (v188849 T → Q × J × w870640 w613442 Kv → F) → v188849 T → Q₁ × J₁ × w870640 w613442 Kv → F :=
    fun x g p => w043798 (fl x) (ν (fl x)) (fun r => Y (fun i => x r.1 (r.2, i)) p.2) (g, p.1)
  refine ⟨Q₁, J₁, inferInstance, inferInstance,
    fun S => w161820 fun p => v777704 (w263970 a κ (wt fun i => S (p.1, p.2, i))), Z, ?_, ?_, ?_, ?_, ?_⟩
  · exact d1.trans (Nat.mul_le_mul_right W (Nat.mul_le_mul_right _ w396367))
  · exact w223984.trans (Nat.mul_le_mul_right a (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cd)))
  · intro S hS
    apply d2
    have hb : Fintype.card (v188849 T) = 2 ^ T := by simp
    have hN : Fintype.card (v188849 T) * Fintype.card Q ≤ W * 2 ^ T := by
      rw [hb, Nat.mul_comm W]; exact Nat.mul_le_mul_left _ hQ
    have := w127860 (κ := κ) a0 hN S (by rw [← Nat.mul_assoc]; exact hS)
    rwa [← Nat.mul_assoc] at this
  · intro x hG
    have hinj := d3 (fl x) hG
    have h0 : w682678 (0 : J₁ × w870640 w613442 Kv → F) = 1 := w537436 fun i => by simp
    have key := w266221 (P := v188849 T × Q₁) hinj (fun r => Y fun i => x r.1 (r.2, i)) w682678 h0
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type] at key
    refine key.trans (Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun q _ => ?_)
    by_cases hc' : w263970 a κ (wt fun i => x g (q, i, v089970))
    · simp [fl, v777704, hc', y2 (fun p => x g (q, p)) hc']
    · simp [fl, v777704, hc']
  ·
    let w057762 : Q ⊕ (Q ⊕ Q₁) × (J₁ × w870640 w613442 Kv) →
        (Q × J × w870640 w613442 Kv ⊕ Q₁ × J₁ × w870640 w613442 Kv) ⊕ Q × (Unit ⊕ J₁ × w870640 w613442 Kv) :=
      Sum.elim (fun q => .inr (q, .inl ()))
        (fun p => Sum.elim (fun q => .inr (q, .inr p.2)) (fun q' => .inl (.inr (q', p.2))) p.1)
    have hA : w851932 (Fintype.card Q * (c * (j + 1) ^ 2 * 2 ^ j * a * (Fintype.card w613442 + Fintype.card Kv + k + 1)))
        fun y : v188849 T → (Q × J × w870640 w613442 Kv ⊕ Q₁ × J₁ × w870640 w613442 Kv) ⊕ Q × (Unit ⊕ J₁ × w870640 w613442 Kv) → F =>
          ∏ g, v777704 (∀ q, (fun o => y g (.inr (q, o))) =
            Sum.elim (fun _ => v777704 (w263970 a κ (wt fun i => y g (.inl (.inl (q, i, v089970))))))
              (Y fun i => y g (.inl (.inl (q, i))))) :=
      w797114.loc (w624417 (J := Q) fun q => w609473 w501625 (Sum.elim
        (fun i => (Sum.inl (Sum.inl (q, i)) : (Q × J × w870640 w613442 Kv ⊕ Q₁ × J₁ × w870640 w613442 Kv) ⊕ Q × (Unit ⊕ J₁ × w870640 w613442 Kv)))
        (fun b => Sum.inr (q, b))))
    have hD : w851932 (d * (j + 1) ^ 4 * W * (Fintype.card (J₁ × w870640 w613442 Kv) + T + 1))
        fun y : v188849 T → (Q × J × w870640 w613442 Kv ⊕ Q₁ × J₁ × w870640 w613442 Kv) ⊕ Q × (Unit ⊕ J₁ × w870640 w613442 Kv) → F =>
          v777704 (w161820 (fun p => y p.1 (w057762 (.inl p.2))) ∧ ∀ g q m, y g (w057762 (.inr (.inr q, m))) =
            w043798 (fun p => y p.1 (w057762 (.inl p.2))) (ν fun p => y p.1 (w057762 (.inl p.2)))
              (fun p => y p.1 (w057762 (.inr (.inl p.2, m)))) (g, q)) :=
      w797114.comp w485701 (f := fun w o => w (w057762 o)) fun o => ⟨w057762 o, id, fun _ => rfl⟩
    have h := w322627 (w797114.mul hA hD) le_rfl fun y => by rw [← w807731, ← w935483]
    refine w797114.mono (w970593 h (fun x g w477336 => Sum.elim
      (fun _ => v777704 (w263970 a κ (wt fun i => x g (.inl (w477336.1, i, v089970))))) (Y fun i => x g (.inl (w477336.1, i))) w477336.2)
      fun x b => ⟨fun ⟨hA', hD'⟩ => ?_, fun ⟨hb, hG, w512847⟩ => ?_⟩) ?_
    · have hb : b = fun g w477336 => Sum.elim
          (fun _ => v777704 (w263970 a κ (wt fun i => x g (.inl (w477336.1, i, v089970))))) (Y fun i => x g (.inl (w477336.1, i))) w477336.2 := by
        funext g w477336
        exact congrFun (hA' g w477336.1) w477336.2
      subst hb
      exact ⟨rfl, hD'.1, funext fun g => funext fun p => hD'.2 g p.1 p.2⟩
    · subst hb
      exact ⟨fun g q => funext fun o => by cases o <;> rfl, hG,
        fun g q m => congrFun (congrFun w512847 g) (q, m)⟩
    · have hn : Fintype.card J₁ ≤ c * (j + 1) * 2 ^ j * a :=
        w223984.trans (Nat.mul_le_mul_right a (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hκ)))
      have := w423252 (c := c) (d := d) (k := k) hQ hn hT a0 (by positivity)
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_unit, Fintype.card_bool]
      linarith

end
end w357961.v810778.w383403
