import P.M43263
import P.M85304
import P.M42683
import P.M69945
import P.M29779
import P.M60084
import P.M38581
import P.M98207
import P.M85154
import P.M42647

namespace w595962

open Matrix

theorem w391956 (p : w810812) (q : w301524) : w464018 := by
  obtain ⟨P, hP, p⟩ := p
  obtain ⟨H, R, hH, hR, q⟩ := q
  refine ⟨fun n => H (n + P n) + P n, fun n => R (n + P n), by fun_prop, by fun_prop,
    fun n K _ A σ U t u hK hA good x => ?_⟩
  obtain ⟨Ω, N, s, d, a, b⟩ := p n K A σ U t u hK hA good x
  replace b (k) (z) (hz : z ∈ v610481 Ω) : (k + P n).factorial • N *ᵥ z ∈ u.ker := by
    obtain ⟨c, e⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (P n) k)
    rw [e, mul_nsmul]
    exact nsmul_mem (b z hz) c
  obtain ⟨⟨L, _, i, y, κ, e, deg, ht⟩, w439389⟩ := q (n + P n) K A σ U t u Ω N
    ⟨hK.1.trans le_self_add, hK.2.trans le_self_add⟩ (hA.trans le_self_add)
    (fun w E c => good w E (le_self_add.trans_lt c)) x s d (fun z o => (a z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (b n _ ⟨m, rfl⟩)
  exact ⟨Ω, N, s, d, a, b _, ⟨L, ‹_›, i, y, κ, e, deg.trans le_self_add, ht.trans (Nat.cast_le.2 le_self_add)⟩, w439389⟩

theorem w947187 : w352187 := fun h =>
  have ⟨_, _, hM, hC, h, level⟩ := w028967 h
  have p := w359516 (w463539 (w907763 w894594) hM hC h level)
    v343273 v259879
  ⟨w391956 p (w053175 w427358 hM hC h),
    w967771 p (w945595 w427358 hM hC h level)⟩

end w595962
