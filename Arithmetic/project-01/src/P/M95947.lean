import P.M05640
import P.M70649
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module
namespace w341306.w618655
open w919206

theorem w964269 : w087046 → w903617 → w210951 → w969249 → w439130.v819083.w864398 → w181619 := by
  intro cp wd w156232 fl w785716
  have ad : ∀ f g : ℕ → ℕ, Primrec f → Primrec g → Primrec fun σ => f σ ^ g σ := fun f g a b => ((cp f g).1 a b).2.2.1
  have w731930 : ∀ k : ℕ, (Primrec fun g : ℕ => w351061.w719260 3 (k * (g + 1) ^ 5)) ∧ Monotone fun g : ℕ => w351061.w719260 3 (k * (g + 1) ^ 5) := w072863 ad
  obtain ⟨T, ⟨w485854, w377402⟩, w665339⟩ : ∃ T, (Primrec T ∧ Monotone T) ∧ w439130.v819083.w811703 T := ⟨_, w731930 _, w785716⟩
  obtain ⟨pE, C, w591178, hC⟩ := w220534 ad w485854 w377402
  refine ⟨_, pE, C, w591178, fun σ b p N ι K _ _ _ y τ w279216 pb w314287 ⟨c, w246440, m, w841755, u, v, ξ, f, fr, w085608, _, w416359, hj, c1, c2⟩ int i => (w919206.v122109 τ i).trans ?_⟩
  choose R hR using fun k : Fin c × Fin p => ((hj k.1).2.2.2 k.2).2
  obtain ⟨t1, t2, w823203⟩ := v833398 (u := fun k : Fin c × Fin p => u k.1 k.2) (v := fun a k => v k.1 a k.2) (fun k => (hR k).2) fun _ => rfl
  obtain ⟨a, a', h⟩ := fl b c m p N ι K y τ u (fun j => v511422 (u j) (v j)) ξ f w246440 w841755 w314287 w085608 (fun a => (w416359 a).1) (fun j => ⟨(hj j).1, (hj j).2.1, fun l e => (hj j).2.1
    (Matrix.det_eq_zero_of_column_eq_zero l fun s => (congrArg (v j s l / ·) e).trans (div_zero _))⟩) c1 c2 int
  rcases w665339 (2 * (b + 1) ^ 5) (Fin p) (Fin c × Fin p) _ (le_trans (by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      nlinarith [Nat.mul_le_mul w246440 pb]) (small b))
    (fun k => w375114 (inj k) (by rw [Fintype.card_option, Fintype.card_fin]; omega) (small b) ((wd _ _ b).2.2 (hR k).1).2.1 ((wd _ _ b).2.2 (hR k).1).2.2) K _
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun k : Fin c × Fin p => v k.1 s k.2) ⟨t1, t2, fun _ _ => rfl, w823203⟩ with ⟨H, H0, w448691, e⟩ | k
  · exact absurd (fr H ((wd _ H _).1 (w448691.1.trans Nat.lt_two_pow_self.le) (v111333 w448691.2)) e) H0
  have h0 := (Height.zero_le_logHeight₁ _).trans (w919206.v122109 τ i)
  exact v952775 w841755 (Nat.one_le_cast.2 finrank_pos) h0 (Real.log_natCast_nonneg N) (v341924 K) (hC σ b w279216) h
    ((k (fun w t => .inr (a w, t)) (fun w t => .inr (a' w, t)) (fun w => (hj _).2.1) fun w => (hj _).2.1).trans (add_le_add le_rfl (w668957 _ K)))
    (w919206.v078602 w246440 pb h0 (Nat.cast_nonneg _) (w919206.v122109 τ) fun l => w156232 b _ K τ _ _ ((hj l.1).2.2.2 l.2).2)

end w341306.w618655
