import P.M16502
import P.M34613
import P.M82103

set_option autoImplicit false
noncomputable section
namespace w837530.v821721
open Matrix Complex MvPolynomial w581521 w175273 w175273.w129794 w892357
open w228282 (co)
open w228282.w468798 (w370598 w719675)

theorem v709014 (a : w481439) (y : w037870) (d : w262357) (t : w432984) (lc : w390167) (cut : w602770) : w973852 := by
  classical
  intro g r M B κ _ θ c w085098 w111452 𝒯 l x Δ k u M0 w654583 w113447 b w097175 w962180 w743629 fb w450000 w464246 hb p m u0
  obtain ⟨G, Φ, π, w656176⟩ := w281695 a y d t lc (w965372 a).w367541 M0 w654583 w962180
  obtain ⟨c₀, 𝒰, c0, w613781, un⟩ := w405995 a y (w965372 a) M0 w113447 b w097175 (w656176.im.2 m)
  obtain ⟨U, o⟩ := un _ G Φ π w656176 w743629
  have w989238 : ∀ c, AnalyticOnNhd ℂ (fun v => w228768 (co M) θ (Φ v) c) G.X := fun k v m => ((o.w464246 v m).1 k.1).mul ((o.w464246 v m).2 k.2)
  have n0 := w097175.ne p (w656176.im.2 m)
  obtain ⟨w802905, w538570, w179563, w413218⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨o.om, o.x, o.w131620, o.conn⟩
  clear o un w962180
  generalize w228768 (co M) θ = Θ at *
  generalize v460018 l x = W at *
  have i : ∀ v ∈ G.X, Φ v ∈ W := fun v m => w656176.im.1.le ⟨v, m, rfl⟩
  have key : ∀ k u, AnalyticOnNhd ℂ (fun v => u (Φ v)) G.X → w448691 W Θ k u → v364617 W Θ (∏ c ∈ 𝒰, X c) k u := fun k u w464246 hb =>
    ⟨hb, w249888 (w279251 a) w656176 c0 m w613781 w802905 w538570 w179563 w413218 w989238 w464246 hb.1 hb.2 w084880⟩
  refine cut _ _ _ _ _ _ _ _ _ fb m (by simpa only [map_prod, eval_X] using w613781.2) n0 w450000 (fun c => key 1 _ (w989238 c) ⟨fun _ _ _ _ s e => by simp [e], 1,
    fun x _ => by simpa using norm_le_pi_norm (Θ x) c⟩) (fun L h => key k _ (fun v m => (w464246 _ Φ v (w656176.w464246 v m).1
      ((G.op.eventually_mem m).mono i)).add (w228282.w468798.P.w239122 (analyticAt_pi_iff.2 fun c => w989238 c v m) L))
        ⟨fun x j x' j' s e => by simp only [hb.1 x j x' j' s e, e, w479638 h, mul_add], ?_⟩) u0
  obtain ⟨⟨C, c⟩, C', c'⟩ := And.intro hb.2 (w387021 h)
  exact ⟨C + C', fun x j => (norm_add_le _ _).trans ((add_le_add (c x j) (c' _)).trans_eq (add_mul _ _ _).symm)⟩
end w837530.v821721
