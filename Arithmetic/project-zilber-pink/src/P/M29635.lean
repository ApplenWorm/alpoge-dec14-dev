import P.M96937
import P.M45150

set_option autoImplicit false
noncomputable section
namespace w399838.w561525.w099478
open w581521 w399838.K
theorem w729448 (σ : ℂ ≃+* ℂ) {S : Set ℂ} (h : ∀ z ∈ S, σ z = z) {z} (m : z ∈ IntermediateField.adjoin ℚ S) : σ z = z := by
  induction m using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact map_ratCast σ x
  | add x y _ _ a b => rw [map_add, a, b]
  | inv x _ a => rw [map_inv₀, a]
  | mul x y _ _ a b => rw [map_mul, a, b]
theorem w266859 {b : ℕ} (h : w524132 b) : ∃ ζ, w123946 (A 1 b) ζ ∧ IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ ↔ w409063 b σ := by
  obtain ⟨-, -, ζ, a, i, e, -⟩ := v783589.w397363 b {z | w123946 b z} h fun _ => id
  exact ⟨ζ, a, (i.tower_top (A := ℚ)).isAlgebraic, fun σ => ⟨fun s z m => w729448 σ (S := {ζ}) (fun x (q : x = ζ) => q ▸ s)
    (e.ge (IntermediateField.subset_adjoin _ _ m)), fun s => w729448 σ s (e.le (IntermediateField.mem_adjoin_simple_self _ _))⟩⟩
theorem v745273 (cn : w964983.w731612) (w040329 : w240050.w650551) (w648164 : w240050.w410158) (it : w240050.w291498) (w537118 : w964983.w388141) (c2 : w581521.F.w171972) (un : w240050.w747509) (w899098 : v568754.w950072)
    (w924829 : w581521.F.w311857) (w485162 : w581521.F.w814132) (w059456 : w581521.F.w406020) (w236842 : w240050.w980100.w912355) (f670928 : w240050.w612598) (w720830 : w240050.w348088) (el : w240050.w159209) (fx : w240050.w719271)
    (w731930 : w240050.w523965) (w384715 : w240050.w705571) (w925231 : w240050.w846882) (w733344 : w240050.w646023) (hk : w240050.w785010) {F : ℕ → ℕ} (g : w265480 F) : w809085 F := fun D R q K Y T => by
  obtain ⟨e, he, -⟩ := f670928 D
  obtain ⟨N₀, n0, n1, mk⟩ := w249577 w924829 w236842 f670928 w720830 el fx w731930 w485162 w059456 (w892406 q.sd (w963061 g R))
    (q.gen R le_rfl 3 ⟨three_pos, dvd_rfl, le_trans (by norm_num) q.sd.1⟩) he
  have fr : ∀ M, F R ≤ F (max R (N₀ * M)) := fun M => g.mono (le_max_left _ _)
  choose ζ w617143 w020316 w209388 using fun M => w266859 (b := F (max R (N₀ * M))) (q.sd.1.trans ((w963061 g R).trans (fr M)))
  obtain ⟨C, c1, w915672, w905775, w383179⟩ := w240050.w707307.w857949.w999781 (K := K) (Y := Y) cn w040329 w648164 it w537118 c2 un w899098 w924829 w236842 f670928 w720830 el w384715 w925231 w733344 hk he n0 mk ζ
    fun M a b => ⟨w020316 M, fun σ s => have f := (w209388 M σ).1 s
      ⟨(w209388 3 σ).2 fun z m => f z (w203318 m (g.mono (max_le_max_left _ (Nat.mul_le_mul_left _ (Nat.le_of_dvd a b))))),
        fun i j => f _ (w203318 (P.w174985 Complex.ofRealHom (w595935 q.sd Complex.ofRealHom (w240050.w925456.v276023 w720830 he) i j))
          (((w599283 (by omega) R).trans (g.le R)).trans (fr M))),
        T _ (le_max_left _ _) _ ⟨mul_pos n0 a, b.mul_left _, le_max_right _ _⟩ σ f⟩⟩
  refine ⟨C, c1, w915672, fun B l M m => ⟨w905775 ▸ w203318 (w617143 M) ?_, w383179 M m.1 m.2.1⟩⟩
  have a1 : ∀ x, A 1 x ≤ F x := fun x => (w599283 (by omega) x).trans (g.le x)
  have a2 : N₀ ≤ F (F B) := n1.trans (((w599283 (by omega) _).trans (g.le _)).trans (g.mono (g.mono l)))
  have a3 : B ≤ F (F B) := (w963061 g _).trans (w963061 g _)
  have w560602 : F (F B) * F (F B) ≤ F (F (F B)) := le_trans (by
    rw [← sq]; exact (Nat.pow_le_pow_left (Nat.le_add_right _ 3) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))) ((w411932 _).trans (a1 _))
  exact (a1 _).trans ((g.mono (g.mono (max_le (l.trans (a3.trans (w963061 g _))) ((Nat.mul_le_mul a2 (m.2.2.trans a3)).trans w560602)))).trans
    (w429721 g (j := 5) (k := 99) (by omega) B))

end w399838.w561525.w099478
