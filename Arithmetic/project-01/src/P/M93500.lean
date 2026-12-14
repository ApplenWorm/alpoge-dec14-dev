import P.M86899
import P.M81824

set_option autoImplicit false
namespace w258468.w301416
open Filter w341306.w618655

theorem w573453 : w258468.w865545 := by
  intro E K _ _ Ω _ _ h w553964 b m p c τ u f ⟨p0, p1, p2, w042049, fr, w085608, t0, v, r, w321856⟩
  classical
  obtain ⟨ψ, a⟩ := w529218 h
  obtain ⟨S, ⟨w087246, w105579, w358612, w862949, w343697, w330112⟩, z, o, w622047, w092675⟩ := (((a.v456095 fr).and ((a.v164908 w085608).and ((eventually_all.2 fun i => a.v164908 (t0 i)).and
    ((eventually_all.2 fun j => (a.v164908 (r j).1).and (a.v511422 (u j) (v j))).and ((eventually_all.2 fun j => eventually_all.2 fun i => a.v485831 ((r j).2 i)).and
      (a.w511153 w321856)))))).and (a.v665726.and (a.v122109.and ((eventually_all.2 fun j => (a.v964276 (v511422 (u j) (v j) ^ m) f).and (a.pow (v511422 (u j) (v j)) m)).and
        (eventually_all.2 fun j => eventually_all.2 fun k => a.w641148 (v511422 (u j) (v j) ^ m / f) τ (u j) 1 k))))).exists
  refine w553964 b m p c (fun i => ψ S (τ i)) (fun j i => ψ S (u j i)) (ψ S f) ⟨p0, p1, p2, w042049, w087246, w105579, w358612, fun j i i' => ψ S (v j i i'),
    fun j => ⟨(w862949 j).2 ▸ (w862949 j).1, w343697 j⟩, ?_⟩
  simp only [w092675, z, o, fun j => (w622047 j).1, fun j => (w622047 j).2, fun j => (w862949 j).2] at w330112
  exact w330112

end w258468.w301416
