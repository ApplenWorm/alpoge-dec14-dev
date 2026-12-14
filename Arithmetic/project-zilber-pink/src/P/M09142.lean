import P.M80438
import P.M97992
import P.M56452
import P.M84981

set_option autoImplicit false
noncomputable section
namespace w399838.M
open w581521 Matrix

theorem w551350 {F G : ℕ → ℕ} {S : w911996} (c2 : w581521.F.w171972) (w040329 : w853321 F S) (nm : w050441 F S) (hG : ∀ R, F R ≤ G R) : w481760 G S := by
  intro D c M R s l cm k σ h
  have w166225 : v080436 3 R := ⟨by norm_num, dvd_rfl, le_trans (by norm_num) s.1⟩
  have fix : ∀ a : ℂ, w123946 (F R) a → σ a = a := fun a ha => h a (w838905 (hG R) (w355405 ha))
  obtain ⟨u, m, w219224⟩ := w581521.w243304.w164232.w657491 l.1 l.2.1 (fix _ (nm D (S.C D) R rfl s M l).ζ) cm.1
    fun i j => fix _ (w040329 D M R c s l cm k i j)
  refine ⟨fix _ (nm D (S.C D) R rfl s 3 w166225).ζ, ⟨u, m⟩, fun u' m' => w581521.w234091.w917721 ?_ w219224⟩
  obtain ⟨β, a, b, e⟩ := w581521.w243304.w164232.w355095 m m'
  simpa [w581521.w240050.w707307.v456095 c2 a cm.1 b.symm] using e M l.1

theorem w777465 {F : ℕ → ℕ} {S : w911996} (c2 : w581521.F.w171972) (w040329 : w853321 F S) (nm : w050441 F S) : w481760 F S :=
  w551350 c2 w040329 nm fun _ => le_rfl

theorem w419368 {F : ℕ → ℕ} {S : w911996} (g : w265480 F) (c2 : w581521.F.w171972) (w040329 : w853321 F S) (nm : w050441 F S) : w481760 (w733626 F) S :=
  w551350 c2 w040329 nm fun R => g.w382937 1

end w399838.M
