import P.M32587

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492

theorem w182180 : w150575 → w112634 → w255762 → w501832 →
    w202577 → w608364 := by
  intro hG w140992 w096587 w589049 hSE w862524 w274997 w148780 p _ m Γ θ B T d c K S ι κ η _ _ _ _ _ _ _ Q x ν w 𝔅 I k
    hΓ w790301 hB hQ w124500 w477261 w285542 hidx w895881
  obtain ⟨G, h1, h2, h3, h4⟩ := hG w274997 p m Γ θ d K S ι κ Q x 𝔅 I k hΓ hQ w285542 hidx
  rw [h1 ν]
  refine hSE w862524 p m c d K S ι κ η ν w 𝔅 k G w477261 ?_ h4
  refine w589049 w096587 w148780 p m B d K _ ι (w388550 𝔅) G w790301 hB h3 ?_
  intro a ha e he
  rw [h2 a] at he
  refine w140992 p m B T K _ ι κ Q (w300491.map C x) (w664170 p m S ι κ) a k I ha w124500 w895881 e ?_
  rw [MvPolynomial.mem_support_iff]
  intro h0
  exact he (h0 ▸ (w388550 𝔅).zero_mem)

end w439130.w078010
