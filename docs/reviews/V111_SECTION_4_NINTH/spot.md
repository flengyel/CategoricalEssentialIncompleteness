# Section 4 spot question

When the target is \(\operatorname{Par}(\mathcal E,\operatorname{Mono})\) for a regular category \(\mathcal E\), the total monomorphism \(\widehat F(m_A)\) represents the regular image of the total interpreted conclusion \(g=\widehat F(c_{A,S})\), up to unique isomorphism over \(Y=\widehat F(S)\). Its partial inverse \(\widehat F(r_A)\) is defined on that image. Indeed, source regularity supplies the image mono \(m_A\), and the assumed partial inverse \(r_A\) gives \(t_A=m_A r_A=\operatorname{ran}(c_{A,S})\) by Lemma A.7. Range preservation and functoriality then give
\[
\widehat F(m_A)\widehat F(r_A)=\operatorname{ran}(g),
\qquad
\widehat F(r_A)\widehat F(m_A)=1_{\widehat F(T_{A,S})}.
\]
These equations hold in any split target of the stated range functor.

To identify the subobject in the stated partial-map target, factor \(g=iq\) in \(\mathcal E\), with \(q\) regular epic and \(i:I\hookrightarrow Y\) monic. The partial identity \([i,i]\) fixes \(g\). Any partial identity \([v,v]\) fixing \(g\) gives a total factorization of \(g\) through \(v\), so the image property gives \(i\le v\). Thus \([i,i]=\operatorname{ran}(g)\), and the two splittings of this idempotent represent the same subobject. In particular, any mono \(v:W\hookrightarrow Y\) through which \(g\) factors admits a unique total \(h:\widehat F(T_{A,S})\to W\) with \(vh=\widehat F(m_A)\). Regularity supplies the image factorization and its universal property in the total category. No regular-functor assumption on \(F\), or separate preservation of finite limits or regular epimorphisms, enters this identification.

Frozen manuscript references: Proposition 4.1 and Lemma A.7.
