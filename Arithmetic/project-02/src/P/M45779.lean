import P.M26430

namespace w439130.w902588

theorem w168612 (s : w801733) (c : w325526) : w900823 := by
  have w112612 : w108889 := s.sub
  have w314930 : w426322 := s.w448804
  have w378633 : w791097 := s.common w112612 w314930
  have w054788 : w556914 := s.inter w378633
  have w558160 : w182389 := s.w569789 w112612
  have w660128 : w543734 := s.w178049 w112612 w314930 w378633 w558160
  have w750647 : w057938 := s.w355158 w314930 w378633
  have w862688 : w994757 := s.level
  have w121859 : w718754 := s.move
  have w408538 : w883592 := s.extend c w862688
  have w626838 : w935786 := s.restr c w408538
  have w132490 : w965877 := s.w405995 c w626838
  have w505226 : w880264 := s.residue c w626838
  have w778773 : w992335 := s.conj c w862688 w626838
  have w007760 : w062208 := s.both c w862688 w626838 w132490
  have w563516 : w638404 := s.map₂ w862688 w007760
  have w596239 : w071562 := s.off c w626838 w132490
  have w486481 : w977303 := s.finite c w862688 w626838
  have w835887 : w922250 := s.w327158 c w862688 w626838 w132490 w486481 w596239
  have w695703 : w766065 := s.sum c w626838 w132490 w596239 w835887
  have w956961 : w922761 := s.frame c w626838 w132490
  have w864409 : w826797 := s.product c w862688 w626838 w132490 w835887 w695703
  have w126560 : w137112 := s.inv c w862688 w626838 w132490 w121859 w778773 w486481 w835887 w695703
  have w297046 : w454994 := s.w050328 c w862688 w626838 w132490 w778773
  have w356634 : w041818 := by
    intro Ω V V' _ _ _ _ _ b
    exact ⟨w112612 Ω V b, w314930 Ω V b, w378633 Ω V b, w054788 Ω V b, w558160 Ω V V' b, w660128 Ω V b,
      w750647 Ω V b⟩
  have w130213 : w379270 := by
    intro L Ω _ _ _ t hb
    exact { w327158 := w835887 L Ω t hb, map₂ := w563516 L Ω t hb, both := w007760 L Ω t hb, off := w596239 L Ω t hb
            finite := w486481 L Ω t hb, product := w864409 L Ω t hb, move := w121859 L Ω t hb
            conj := w778773 L Ω t hb, inv := w126560 L Ω t hb, residue := w505226 L Ω t hb
            w405995 := w132490 L Ω t hb, level := w862688 L Ω t hb, w050328 := w297046 L Ω t hb
            w683356 := fun N => by
              obtain ⟨hc, π, hπ⟩ := w626838 L Ω t hb N
              exact ⟨hc, π, hπ.1, hπ.2.1, hπ.2.2, w695703 L Ω t hb N π hπ, w956961 L Ω t hb N π hπ⟩ }
  have w943697 : w926366 := s.w032686 w356634 w130213
  have w372788 : w318912 := s.w500254 w356634 w130213 w943697
  have w461577 : w355628 := s.w083428 w356634 w130213 w943697 w372788
  have w432039 : w414119 := s.w513232 w356634 w130213 w372788
  have w135264 : w282640 := s.dProd w356634 w130213 w372788
  have w981547 : w369092 := s.w271400 w356634 w130213 w943697 w372788 w432039
  have w388781 : w797572 := s.w997159 w356634 w130213 w943697 w372788 w981547
  have w353046 : w375585 := s.w151278 w356634 w130213 w943697 w372788 w135264 w981547 w388781
  have w529745 : w209492 := s.w658844 w356634 w130213 w943697 w372788 w461577
  have w384492 : w043087 := s.w876508 w356634 w130213
  have w301854 : w691668 := s.w239689 w356634 w130213 c w943697 w372788 w384492
  have w413315 : w542163 := s.w018634 w356634 w130213 w943697 w372788 w384492
  have w162735 : w896531 := s.w450702 w356634 w130213 c w943697 w372788 w461577
  have w504122 : w662699 := s.w874641 w356634 w130213 c w943697 w372788 w461577 w413315 w162735
  have w212065 : w424252 := s.w379835 w356634 w130213 w943697 w372788 w461577 w981547 w529745 w353046 w504122
  have w622530 : w069221 := s.w641199 w356634 w130213 w943697 w372788 w461577 w981547 w388781 w529745 w212065
  refine ⟨w356634, w130213, ?_⟩
  intro L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _
  exact ⟨w943697 L Ω t hb V V' V'', w372788 L Ω t hb V V' V'', w461577 L Ω t hb V V' V'',
    w432039 L Ω t hb V V' V'', w981547 L Ω t hb V V' V'', w388781 L Ω t hb V V' V'',
    w353046 L Ω t hb V V' V'', w135264 L Ω t hb V V' V'', w212065 L Ω t hb V V' V'',
    w529745 L Ω t hb V V' V'', w622530 L Ω t hb V V' V'', w384492 L Ω t hb V V' V'',
    w301854 L Ω t hb V V' V''⟩

end w439130.w902588
