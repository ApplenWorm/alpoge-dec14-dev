import P.M42851
import P.M91826
import P.M65558
import P.M17305
import P.M62870
import P.M38003
set_option autoImplicit false
noncomputable section
namespace w581521.w438664
open w209888.w119390

theorem w474034 : w914429 := w544678.w713216

theorem w530861 : w883935 := fun d J => w795855.w587287 (fun _ _ _ w042989 z h => ⟨_, Polynomial.leadingCoeff_ne_zero.2 w042989,
  w482369 w042989 z h _ (.inl rfl), w482369 w042989 z h _ (.inr rfl)⟩) d J fun _ => w919638 le_rfl

theorem w032763 : w511138 := fun n => by
  obtain ⟨c, h⟩ := w671154 n
  refine ⟨n * n + n + 4 + (2 * c + 3), fun k X b fd hX hb => ?_⟩
  obtain ⟨s, s0, s1, s2⟩ := h k b X fd (by linarith) fun i => ⟨(hb i).1, (hb i).2.imp fun d e => ⟨e.1, by
    rintro _ (rfl | rfl)
    exacts [e.2.1, e.2.2]⟩⟩
  obtain ⟨r, w086941, w575353, r1, r2, w080042⟩ := w322545.w541907 (fun L _ _ => w800825) k b s fd hX (fun i => (hb i).1) s0 s1 s2
  exact ⟨r, w086941, w575353, r1, r2, fun p v => w080042 p v.ν v.σ v.w173738 v.hp.1 (v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 v.hp.1.one_lt)))
    fun a => (v.fr a).2⟩
end w581521.w438664
