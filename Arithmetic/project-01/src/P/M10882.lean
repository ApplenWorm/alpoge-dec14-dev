import P.M09621
import P.M98675

set_option autoImplicit false
namespace w419881.w270008
open w688233

theorem w698839 : w512857 := by
  intro Γ ι _ κ _ n
  refine ⟨w570362.2 w297237, fun h => w570362.2 (w584897 h), fun h => ⟨w570362.2 (w570362.1 h).opt, fun h' => w570362.2 ((w570362.1 h).v688623 h'),
    fun h' => ⟨w570362.2 ((w570362.1 h).v227210 (w570362.1 h')), w570362.2 ((w570362.1 h).v078602 (w570362.1 h'))⟩⟩, fun _ => .rfl,
    fun v => v078156 (u := fun a => w707904.cd (v a).1) (v := fun a => w707904.cd (v a).2), fun w i h h' => ?_,
    fun v h => ⟨v560712 Primrec.succ h, (v560712 v132842 h :), (v560712 v780494 h :), fun v' h' => ?_, fun A h' => v720774 w044465 h' h⟩, _, Primrec.const 0, fun _ => rfl⟩
  · obtain ⟨g, p, q⟩ := v720774 (w322752 0) h h'
    exact ⟨g, p, fun a => (v601682 (w707904.cd ∘ w a) (i a)).trans (q a)⟩
  · obtain ⟨g, p, q⟩ := h
    obtain ⟨g', p', q'⟩ := h'
    exact ⟨_, Primrec.eq.comp p p', fun a => by rw [← q, ← q']; exact w707904.inj.eq_iff.symm⟩

end w419881.w270008
