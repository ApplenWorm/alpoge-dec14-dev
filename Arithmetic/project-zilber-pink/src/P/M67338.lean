import P.M02216
import P.M03660

set_option autoImplicit false
noncomputable section
namespace w299695.U.w802107
open w810138

theorem w839729 (f : w409063) : w240160 := fun w683382 g j M W K l1 w079641 _ _ hW => by
  have m1 := f.w505413 g M _ l1.1
  have w066881 := f.w505413 _ M _ w079641.1
  have n1 := (f.w398042 _ _ _ (f.w602140 _ _ _ _ _ m1).1).2.2.2.2
  have w570428 := (f.w398042 _ _ _ (f.w602140 _ _ _ _ _ w066881).1).2.2.2
  have H : w947202 (w499241 g) (w814753 M) (w499241 (j * g)) (w814753 M) (F.w989219 (w499241 g) (F.w357546 (w814753 M)))
      (F.dim (w499241 g) (F.w357546 (w814753 M))) (F.w989219 (w499241 (j * g)) (F.w357546 (w814753 M)))
      (F.dim (w499241 (j * g)) (F.w357546 (w814753 M))) w283160 fun c i => c ∘ Sum.map (v276258 i) (v276258 i) := by
    refine ⟨fun W K a b => ((f.w508321 _ _ _ _ _ m1).1 W K a b).imp fun p c => ⟨c.1, fun τ h => (c.2 h).2⟩,
      fun W a => ⟨a.2.1, a.1⟩, fun W d a b => ?_, m1.ne, (f.w227671 _ _ _ _ _ w066881).1, fun W W' a => (w570428.2 W a).2 W',
      fun τ h => ⟨((w683382 g j).1 τ h).1, ((w683382 g j).1 τ h).2 M⟩, fun u => ⟨Sum.elim
        (fun a => u (finProdFinEquiv.symm a).1 (.inl (finProdFinEquiv.symm a).2))
        fun a => u (finProdFinEquiv.symm a).1 (.inr (finProdFinEquiv.symm a).2), ?_⟩⟩
    · have h := (n1 W a).1.1
      rw [b] at h
      obtain ⟨c, c1, c2⟩ := h
      exact ⟨c (Fin.last d).castSucc, (c2 _).1, lt_of_lt_of_le (c1 (Fin.castSucc_lt_last _)) (c2 _).2,
        (n1 _ (c2 _).1).1.2 ⟨c ∘ Fin.castSucc, c1.comp Fin.strictMono_castSucc, fun i =>
          ⟨(c2 _).1, c1.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))⟩⟩⟩
    · funext i o
      cases o <;> simp only [Function.comp, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, v276258,
        Equiv.symm_apply_apply]
  obtain ⟨p, h1, h2, Y, h3, h4⟩ := H.v044035 hW K
  exact ⟨p, h1, h2, h4.trans (w570428.1 _ _ h3)⟩

end w299695.U.w802107
