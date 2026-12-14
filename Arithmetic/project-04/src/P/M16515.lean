import P.M61470
import P.M80183
set_option autoImplicit false

noncomputable section
namespace w258468.w610848.C

theorem w996693 (w269440 : w803620.w866873) (w840570 : w803620.w931621) (w706332 : w803620.w015025) (w499190 : w803620.w681056) (w988774 : w258468.C.w605964) (w654679 : w258468.C.w455496) (w281308 : w258468.C.w383113) : w258468.C.w243879 := by
  intro k K _ _ _ _ fg σ _ _ z D f ι _ b μ w l e T w379032 hb ⟨w702372, y, g, tb, w586492, hg⟩ ⟨j, tr⟩ hT
  have rr := (w988774 k K fg σ z D f).1 μ
  obtain ⟨N, x, 𝒢, pd, fin, pu⟩ := w654679 k K fg σ z D f ι b μ w w379032 hb
  obtain ⟨O, u, i, A, m, t, a1, a2, a3, w560602, w531508, w142267, a7⟩ := v537254 f w269440 w840570 (b j) tr (fun O n => by_contra fun c => n (by
      have := hb O
      rwa [if_neg fun h => c (h j)] at this)) e T hT _ w379032.choose_spec (fun Φ => w641148 f w706332 w499190 w702372 tb w586492 fun a s => ((rr l).1 _).1 (hg a s))
    𝒢 (fun O s => let ⟨_, _, _, u, i, v, _⟩ := pd O s; ⟨u, i, v⟩) fin (w258468.C.w608293 D μ) (fun m => (rr m).2.1 w379032) (fun m g => ((rr m).1 g).1) pu (w258468.C.w219439 k)
    fun O u i T v p s => ((w281308 k K fg σ).1 O u i T v p s).imp fun _ q => ⟨q.1, q.2, q.2.2.2.2.1⟩
  exact ⟨O, u, i, A, m, t, a1, a2, a3, w560602, w531508, w142267 _, a7⟩
end w258468.w610848.C
